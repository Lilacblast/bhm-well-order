import Std

/- Selective first-move minimality for finite-mass precursors.
   Uses propositional choice. No dependency on Mathlib. -/
namespace IHMS2

universe u

section Chain

variable {A : Type u} (r : A → A → Prop)

private theorem aboveWitness {q : A → Prop} {x : A}
    (h : ¬ ∀ t, q t → t = x ∨ r t x) : ∃ t, q t ∧ t ≠ x ∧ ¬ r t x := by
  apply Classical.byContradiction
  intro a
  apply h
  intro t ht
  exact Classical.or_iff_not_imp_left.mpr fun ne =>
    Classical.byContradiction fun nr => a ⟨t, ht, ne, nr⟩

def NonemptyChain (p : A → Prop) : Prop :=
  (∃ x, p x) ∧ ∀ x y, p x → p y → x = y ∨ r x y ∨ r y x

def Lub (p : A → Prop) (l : A) : Prop :=
  (∀ x, p x → x = l ∨ r x l) ∧
  ∀ z, (∀ x, p x → x = z ∨ r x z) → l = z ∨ r l z

/-- The strict version of the chain-complete fixed point argument. -/
theorem noStrictProgress (irr : ∀ x, ¬ r x x)
    (tr : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (base : A) (grow : ∀ x, ∃ y, r x y)
    (complete : ∀ p, NonemptyChain r p → ∃ l, Lub r p l) : False := by
  classical
  let f := fun x => Classical.choose (grow x)
  have step (x) : r x (f x) := Classical.choose_spec (grow x)
  -- Work above base so that base is the least element of the generated class.
  let above := fun x => x = base ∨ r base x
  let closed := fun p : A → Prop => p base ∧ (∀ x, p x → p (f x)) ∧
    ∀ q l, NonemptyChain r q → (∀ x, q x → p x) → Lub r q l → p l
  let B := fun x => ∀ p, closed p → p x
  have b0 : B base := fun _ h => h.1
  have bs (x) (hx : B x) : B (f x) := fun p h => h.2.1 x (hx p h)
  have bl (q l) (c : NonemptyChain r q) (s : ∀ x, q x → B x)
      (u : Lub r q l) : B l :=
    fun p h => h.2.2 q l c (fun x hx => s x hx p h) u
  have allAbove (x) (hx : B x) : above x := by
    apply hx
    refine ⟨Or.inl rfl, ?_, ?_⟩
    · intro y hy
      rcases hy with e|v
      · subst y; exact Or.inr (step _)
      · exact Or.inr (tr v (step _))
    · intro q l c s u
      obtain ⟨y, hy⟩ := c.1
      rcases u.1 y hy with e|v
      · subst y; exact s _ hy
      rcases s _ hy with e|w
      · subst y; exact Or.inr v
      · exact Or.inr (tr w v)
  let extreme := fun x => ∀ y, B y → r y x → f y = x ∨ r (f y) x
  have split (x) (bx : B x) (e : extreme x) (y) (by' : B y) :
      y = x ∨ r y x ∨ f x = y ∨ r (f x) y := by
    let p := fun t => B t ∧ (t = x ∨ r t x ∨ f x = t ∨ r (f x) t)
    suffices closed p from (by' p this).2
    refine ⟨⟨b0,?_⟩,?_,?_⟩
    · rcases allAbove x bx with h|h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h)
    · intro t ht
      refine ⟨bs t ht.1,?_⟩
      rcases ht with ⟨bt, a|a|a|a⟩
      · subst t; exact Or.inr (Or.inr (Or.inl rfl))
      · exact (e t bt a).imp_right Or.inl
      · exact Or.inr (Or.inr (Or.inr (a.symm ▸ step t)))
      · exact Or.inr (Or.inr (Or.inr (tr a (step t))))
    · intro q l c s u
      refine ⟨bl q l c (fun t ht => (s t ht).1) u,?_⟩
      by_cases h : ∀ t, q t → t = x ∨ r t x
      · exact (u.2 x h).imp_right Or.inl
      obtain ⟨t,ht,hne,hnt⟩ := aboveWitness r h
      right; right
      rcases (s t ht).2 with a|a|a|a
      · exact False.elim (hne a)
      · exact False.elim (hnt a)
      · rw [a]; exact u.1 t ht
      · rcases u.1 t ht with b|b
        · exact Or.inr (b ▸ a)
        · exact Or.inr (tr a b)
  have allExtreme (x) (hx : B x) : extreme x := by
    let p := fun t => B t ∧ extreme t
    suffices closed p from (hx p this).2
    refine ⟨⟨b0,?_⟩,?_,?_⟩
    · intro y hy h
      rcases allAbove y hy with a|a
      · subst y; exact False.elim (irr _ h)
      · exact False.elim (irr _ (tr a h))
    · intro t ht
      refine ⟨bs _ ht.1,?_⟩
      intro y hy h
      rcases split t ht.1 ht.2 y hy with a|a|a|a
      · subst y; exact Or.inl rfl
      · rcases ht.2 y hy a with b|b
        · exact Or.inr (b.symm ▸ step t)
        · exact Or.inr (tr b (step t))
      · exact False.elim (irr _ (a ▸ h))
      · exact False.elim (irr _ (tr h a))
    · intro q l c s u
      refine ⟨bl q l c (fun t ht => (s t ht).1) u,?_⟩
      intro y hy h
      have bad : ¬ ∀ t, q t → t = y ∨ r t y := by
        intro b
        rcases u.2 y b with v|v
        · exact irr _ (v ▸ h)
        · exact irr _ (tr v h)
      obtain ⟨t,ht,hne,hnt⟩ := aboveWitness r bad
      have hyt : r y t := by
        rcases split t (s t ht).1 (s t ht).2 y hy with a|a|a|a
        · exact False.elim (hne a.symm)
        · exact a
        · exact False.elim (hnt (a ▸ step t))
        · exact False.elim (hnt (tr (step t) a))
      rcases u.1 t ht with v|v
      · subst t; exact (s l ht).2 y hy h
      rcases (s t ht).2 y hy hyt with w|w
      · exact Or.inr (w.symm ▸ v)
      · exact Or.inr (tr w v)
  have c : NonemptyChain r B := by
    refine ⟨⟨base,b0⟩,?_⟩
    intro x y bx by'
    rcases split x bx (allExtreme x bx) y by' with a|a|a|a
    · exact Or.inl a.symm
    · exact Or.inr (Or.inr a)
    · exact Or.inr (Or.inl (a ▸ step x))
    · exact Or.inr (Or.inl (tr (step x) a))
  obtain ⟨l,u⟩ := complete B c
  have b := bl B l c (fun _ h => h) u
  rcases u.1 (f l) (bs l b) with v|v
  · exact irr _ (v ▸ step l)
  · exact irr _ (tr (step l) v)

end Chain

#print axioms noStrictProgress

section LeastNat

theorem leastWitness {p : Nat → Prop} (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ k, p k → n ≤ k := by
  classical
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases m : ∀ k, p k → n ≤ k
    · exact ⟨n,hn,m⟩
    apply Classical.byContradiction
    intro no
    apply m
    intro k hk
    exact Nat.le_of_not_lt fun lt => no (ih k lt hk)

end LeastNat

/-- `keep a b` allows an unchanged cell or a decrease of the natural rank.
A missing cell is represented by an element of rank zero in the application. -/
structure LimitData (A : Type u) where
  rank : A → Nat
  keep : A → A → Prop
  opened : A → Prop
  refl : ∀ a, keep a a
  tr : ∀ ⦃a b c⦄, keep a b → keep b c → keep a c
  drop : ∀ ⦃a b⦄, keep a b → a ≠ b → rank b < rank a

namespace LimitData

variable {A : Type u} (D : LimitData A)

def Across (x y : Nat → A) := ∀ i, D.keep (x i) (y i)

def Pivot (x y : Nat → A) (k : Nat) :=
  (∀ i, i < k → x i = y i) ∧ x k ≠ y k ∧ D.opened (y k)

def Improves (x y : Nat → A) := D.Across x y ∧ ∃ k, D.Pivot x y k

theorem irr (x) : ¬ D.Improves x x := by
  rintro ⟨_,k,_,ne,_⟩
  exact ne rfl

theorem weak {a b} (ab : D.keep a b) : D.rank b ≤ D.rank a := by
  by_cases e : a = b
  · subst a; exact Nat.le_refl _
  exact Nat.le_of_lt (D.drop ab e)

theorem trans {x y z} (xy : D.Improves x y) (yz : D.Improves y z) :
    D.Improves x z := by
  refine ⟨fun i => D.tr (xy.1 i) (yz.1 i), ?_⟩
  obtain ⟨k,pk,dk,ok⟩ := xy.2
  obtain ⟨j,pj,dj,oj⟩ := yz.2
  by_cases lt : k < j
  · refine ⟨k,fun i l => (pk i l).trans (pj i (Nat.lt_trans l lt)), ?_, ?_⟩
    · rw [← pj k lt]; exact dk
    · rw [← pj k lt]; exact ok
  · have le := Nat.le_of_not_lt lt
    refine ⟨j,fun i l => (pk i (Nat.lt_of_lt_of_le l le)).trans (pj i l), ?_,oj⟩
    intro e
    have h := Nat.lt_of_lt_of_le (D.drop (yz.1 j) dj) (D.weak (xy.1 j))
    rw [e] at h
    exact Nat.lt_irrefl _ h

def Later (x y : Nat → A) := x = y ∨ D.Improves x y

theorem laterTrans {x y z} (a : D.Later x y) (b : D.Later y z) : D.Later x z := by
  rcases a with e|a
  · subst y; exact b
  rcases b with e|b
  · subst z; exact Or.inr a
  exact Or.inr (D.trans a b)

theorem compareCells {x y} (h : D.Later x y) : D.Across x y := by
  rcases h with e|h
  · subst y; exact fun _ => D.refl _
  exact h.1

def OnPrefix (x y : Nat → A) (n : Nat) := ∀ i, i ≤ n → x i = y i

def Stable (p : (Nat → A) → Prop) (l : Nat → A) :=
  ∀ n, ∃ x, p x ∧ ∀ y, p y → D.Later x y → OnPrefix y l n

theorem simultaneous {p} (chain : NonemptyChain D.Improves p)
    (x y) (hx : p x) (hy : p y) : ∃ z, p z ∧ D.Later x z ∧ D.Later y z := by
  rcases chain.2 x y hx hy with e|a|b
  · exact ⟨y,hy,Or.inl e,Or.inl rfl⟩
  · exact ⟨y,hy,Or.inr a,Or.inl rfl⟩
  exact ⟨x,hx,Or.inl rfl,Or.inr b⟩

theorem stableExists {p} (chain : NonemptyChain D.Improves p) :
    ∃ l, D.Stable p l := by
  classical
  have point (i : Nat) : ∃ x, p x ∧ ∀ y, p y → D.Later x y → y i = x i := by
    obtain ⟨a,ha⟩ := chain.1
    let q := fun n => ∃ y, p y ∧ D.rank (y i) = n
    obtain ⟨n,⟨x,hx,e⟩,mn⟩ := leastWitness (p:=q) ⟨_,a,ha,rfl⟩
    refine ⟨x,hx,?_⟩
    intro y hy xy
    apply Classical.byContradiction
    intro ne
    have lt := D.drop (D.compareCells xy i) (Ne.symm ne)
    rw [e] at lt
    exact Nat.not_lt_of_le (mn _ ⟨y,hy,rfl⟩) lt
  let a := fun i => Classical.choose (point i)
  have ha (i) : p (a i) ∧ ∀ y, p y → D.Later (a i) y → y i = a i i :=
    Classical.choose_spec (point i)
  refine ⟨fun i => a i i,?_⟩
  intro n
  induction n with
  | zero =>
    refine ⟨a 0,(ha 0).1,?_⟩
    intro y hy xy i le
    have : i = 0 := Nat.eq_zero_of_le_zero le
    subst i; exact (ha 0).2 y hy xy
  | succ n ih =>
    obtain ⟨x,hx,s⟩ := ih
    obtain ⟨z,hz,xz,az⟩ := D.simultaneous chain x _ hx (ha (n+1)).1
    refine ⟨z,hz,?_⟩
    intro y hy zy i le
    rcases Nat.eq_or_lt_of_le le with e|lt
    · subst i; exact (ha _).2 y hy (D.laterTrans az zy)
    exact s y hy (D.laterTrans xz zy) i (Nat.le_of_lt_succ lt)

/-- Both the coordinate conditions and the first differing position are
decided on finite prefixes. -/
theorem finiteLater {x y}
    (h : ∀ n, ∃ a b, D.Later a b ∧ OnPrefix a x n ∧ OnPrefix b y n) :
    D.Later x y := by
  classical
  by_cases eq : x = y
  · exact Or.inl eq
  have someDiff : ∃ n, x n ≠ y n := by
    apply Classical.byContradiction
    exact fun no => eq (funext fun i => Classical.byContradiction fun ne => no ⟨i,ne⟩)
  obtain ⟨k,ne,mn⟩ := leastWitness someDiff
  have first (i) (lt : i < k) : x i = y i :=
    Classical.byContradiction fun bad => Nat.not_lt_of_le (mn i bad) lt
  right
  refine ⟨?_,k,first,ne,?_⟩
  · intro i
    obtain ⟨a,b,ab,aa,bb⟩ := h i
    rw [← aa i (Nat.le_refl _), ← bb i (Nat.le_refl _)]
    exact D.compareCells ab i
  obtain ⟨a,b,ab,aa,bb⟩ := h k
  have neq : a k ≠ b k := by
    rw [aa k (Nat.le_refl _), bb k (Nat.le_refl _)]
    exact ne
  rcases ab with e|ab
  · subst b; exact False.elim (neq rfl)
  obtain ⟨j,pr,nd,op⟩ := ab.2
  have jk := Nat.le_of_not_lt fun l => neq (pr k l)
  have kj : k ≤ j := by
    apply Nat.le_of_not_lt
    intro lt
    apply nd
    rw [aa j jk,bb j jk]
    exact first j lt
  have e := Nat.le_antisymm jk kj
  subst j
  rw [← bb k (Nat.le_refl _)]
  exact op

theorem stableLub {p l} (chain : NonemptyChain D.Improves p)
    (stable : D.Stable p l) : Lub D.Improves p l := by
  constructor
  · intro x hx
    apply D.finiteLater
    intro n
    obtain ⟨y,hy,s⟩ := stable n
    obtain ⟨z,hz,xz,yz⟩ := D.simultaneous chain x y hx hy
    exact ⟨x,z,xz,fun _ _ => rfl,s z hz yz⟩
  · intro z hz
    apply D.finiteLater
    intro n
    obtain ⟨y,hy,s⟩ := stable n
    exact ⟨y,z,hz y hy,s y hy (Or.inl rfl),fun _ _ => rfl⟩

/-- A minimal pivot after a stabilized prefix has to stay open even at
the limit. The pivot may be used repeatedly before its final value. -/
theorem cofinalOpen {p l} (chain : NonemptyChain D.Improves p)
    (stable : D.Stable p l) (nogreatest : ∀ x, p x → ∃ y, p y ∧ D.Improves x y) :
    ∀ n, ∃ i, n < i ∧ D.opened (l i) := by
  intro n
  obtain ⟨x,hx,s⟩ := stable n
  let q := fun k => ∃ y, p y ∧ D.Improves x y ∧ D.Pivot x y k
  have nonempty : ∃ k, q k := by
    obtain ⟨y,hy,xy⟩ := nogreatest x hx
    obtain ⟨k,hk⟩ := xy.2
    exact ⟨k,y,hy,xy,hk⟩
  obtain ⟨k,⟨y,hy,xy,_,d,_⟩,mn⟩ := leastWitness nonempty
  refine ⟨k, Nat.lt_of_not_le (fun kn => d ((s x hx (Or.inl rfl) k kn).trans
    (s y hy (Or.inr xy) k kn).symm)), ?_⟩
  obtain ⟨t,ht,b⟩ := stable k
  obtain ⟨z,hz,yz,tz⟩ := D.simultaneous chain y t hy ht
  have xz : D.Improves x z := by
    rcases yz with e|a
    · subst z; exact xy
    exact D.trans xy a
  have strict := Nat.lt_of_le_of_lt (D.weak (D.compareCells yz k)) (D.drop (xy.1 k) d)
  obtain ⟨j,pr,nd,op⟩ := xz.2
  have kj := mn j ⟨z,hz,xz,pr,nd,op⟩
  have jk : j ≤ k := by
    apply Nat.le_of_not_lt
    intro lt
    rw [pr k lt] at strict
    exact Nat.lt_irrefl _ strict
  have e := Nat.le_antisymm jk kj
  subst j
  rw [← b z hz tz k (Nat.le_refl _)]
  exact op

end LimitData

#print axioms LimitData.cofinalOpen

/-- A class closed under nonterminal stabilized limits cannot have an
initial row and a strict successor for every row. -/
theorem LimitData.noRows {A : Type u} (D : LimitData A) (good : (Nat → A) → Prop)
    (init : ∃ x, good x)
    (grow : ∀ x, good x → ∃ y, good y ∧ D.Improves x y)
    (limit : ∀ l,
      (∀ n, ∃ x, good x ∧ D.Across x l ∧ OnPrefix x l n) →
      (∀ n, ∃ i, n < i ∧ D.opened (l i)) → good l) : False := by
  classical
  let R := fun x y : Subtype good => D.Improves x.val y.val
  obtain ⟨x,hx⟩ := init
  refine noStrictProgress R (fun _ => D.irr _) (fun _ _ _ a b => D.trans a b) ⟨x,hx⟩ ?_ ?_
  · intro a
    obtain ⟨y,hy,step⟩ := grow _ a.property
    exact ⟨⟨y,hy⟩,step⟩
  intro p chain
  let q := fun y => ∃ hy : good y, p ⟨y,hy⟩
  have c : NonemptyChain D.Improves q := by
    constructor
    · obtain ⟨y,hy⟩ := chain.1
      exact ⟨y.val,y.property,hy⟩
    · rintro a b ⟨ha,pa⟩ ⟨hb,pb⟩
      exact (chain.2 _ _ pa pb).imp_left (congrArg Subtype.val)
  obtain ⟨l,stable⟩ := D.stableExists c
  have lub := D.stableLub c stable
  have gl : good l := by
    by_cases m : q l
    · obtain ⟨hl,_⟩ := m; exact hl
    have ng : ∀ a, q a → ∃ b, q b ∧ D.Improves a b := by
      intro a ha
      apply Classical.byContradiction
      intro no
      have aa : ∀ b, q b → b = a ∨ D.Improves b a := by
        intro b hb
        rcases c.2 b a hb ha with e|v|v
        · exact Or.inl e
        · exact Or.inr v
        exact False.elim (no ⟨b,hb,v⟩)
      rcases lub.1 a ha with e|v
      · exact m (e ▸ ha)
      rcases lub.2 a aa with e|w
      · exact m (e.symm ▸ ha)
      exact D.irr _ (D.trans v w)
    apply limit l _ (D.cofinalOpen c stable ng)
    intro n
    obtain ⟨a,ha,s⟩ := stable n
    exact ⟨a,ha.choose,D.compareCells (lub.1 a ha),s a ha (Or.inl rfl)⟩
  refine ⟨⟨l,gl⟩,?_,?_⟩
  · intro a ha
    exact (lub.1 _ ⟨a.property,ha⟩).imp_left Subtype.ext
  · intro a ha
    refine (lub.2 a.val ?_).imp_left Subtype.ext
    rintro b ⟨hb,pb⟩
    exact (ha ⟨b,hb⟩ pb).imp_left (congrArg Subtype.val)

#print axioms LimitData.noRows

/-- The gap relation remembers nonempty paths. Its only composition law
needed below is concatenation at a nondecreasing intermediate value. -/
structure Gap (X : Type u) where
  E : X → X → Prop
  V : X → X → Prop
  mass : X → Nat
  G : X → X → Prop
  cmp : ∀ a b, V a b ∨ V b a
  vt : ∀ ⦃a b c⦄, V a b → V b c → V a c
  sound : ∀ ⦃a b⦄, E a b → V a b
  fall : ∀ ⦃a b⦄, G a b → mass b < mass a
  concat : ∀ ⦃a b c⦄, G a b → V a b → G b c → G a c
  absorb : ∀ ⦃a b c⦄, E a c → G b c → V a b → E a b

namespace Gap

variable {X : Type u} (S : Gap X)

structure Cell where
  val : X
  allow : X → Prop
  sub : ∀ {y}, allow y → S.G val y
  down : ∀ {y z}, allow y → S.V val y → S.G y z → allow z

def free (x : X) : S.Cell :=
  ⟨x,S.G x,fun h => h,fun l v g => S.concat l v g⟩

def rank : Option S.Cell → Nat
  | none => 0
  | some a => S.mass a.val + 1

def Can (a b : S.Cell) := a.allow b.val ∧ S.V a.val b.val

def keeps (a b : Option S.Cell) := a = b ∨ b = none ∨
    ∃ x y, a = some x ∧ b = some y ∧ S.Can x y

def Open (a : Option S.Cell) := ∃ x, a = some (S.free x)

def limits : LimitData (Option S.Cell) where
  rank := S.rank
  keep := S.keeps
  opened := S.Open
  refl := fun _ => Or.inl rfl
  tr := by
    intro a b c ab bc
    rcases bc with e|e|⟨y,z,ey,ez,l,v⟩
    · subst c; exact ab
    · exact Or.inr (Or.inl e)
    subst b c
    rcases ab with e|e|⟨x,w,ex,ew,l',v'⟩
    · subst a; exact Or.inr (Or.inr ⟨y,z,rfl,rfl,l,v⟩)
    · contradiction
    cases ew
    exact Or.inr (Or.inr ⟨x,z,ex,rfl,x.down l' v' (y.sub l),S.vt v' v⟩)
  drop := by
    intro a b ab ne
    rcases ab with e|e|⟨x,y,ex,ey,l,_⟩
    · contradiction
    · subst b; cases a
      · contradiction
      exact Nat.zero_lt_succ _
    subst a b
    exact Nat.succ_lt_succ (S.fall (x.sub l))

abbrev Row := Nat → Option S.Cell
abbrev Pool (X : Type u) := Nat → X → Prop
abbrev Item (X : Type u) := Nat × X
abbrev Stream (X : Type u) := Nat → Item X

def Bad (x : Nat → X) := ∀ i j, i < j → ¬ S.E (x i) (x j)

def Inc (idx : Nat → Nat) := ∀ i j, i < j → idx i < idx j

structure Run (P : Pool X) (s : Stream X) : Prop where
  inc : Inc (fun i => (s i).1)
  bad : S.Bad (fun i => (s i).2)
  mem : ∀ n, P (s n).1 (s n).2

def HasRun (P : Pool X) := ∃ s, S.Run P s

def chosen (r : S.Row) : Pool X := fun i x => ∃ c, r i = some c ∧ c.val = x
def offers (r : S.Row) : Pool X := fun i x => ∃ c, r i = some c ∧ c.allow x

theorem pull {a b : S.Row} (ab : S.limits.Across a b) {i x}
    (z : S.offers b i x) : S.offers a i x := by
  obtain ⟨c,ec,l⟩ := z
  have k : S.keeps (a i) (some c) := ec ▸ ab i
  rcases k with e|e|⟨p,q,ep,eq,lp,vp⟩
  · exact ⟨c,e,l⟩
  · contradiction
  cases eq
  exact ⟨p,ep,p.down lp vp (c.sub l)⟩

/-- Work in an origin family closed under taking predecessors.
Only finitely many origins may occur before a fixed index. -/
structure Origins (O : Pool X) : Prop where
  closed : ∀ ⦃i x y⦄, O i x → S.G x y → O i y
  small : ∀ i f, (∀ j, O i (f j)) → ¬ S.Bad f

structure Good (O : Pool X) (r : S.Row) : Prop where
  src : ∀ i c, r i = some c → O i c.val
  bad : ∀ i j a b, r i = some a → r j = some b → i < j → ¬ S.E a.val b.val
  safe : ∀ i j a b z, r i = some a → r j = some b → i < j → b.allow z → ¬ S.E a.val z
  bound : ∀ s, S.Run (S.offers r) s →
    ∀ n a, r (s n).1 = some a → S.V a.val (s n).2
  live : S.HasRun (S.offers r)

end Gap

/-- An unbounded supply of eligible indices gives a strictly increasing stream. -/
theorem cofinalSubseq {p : Nat → Prop} (h : ∀ n, ∃ j, n < j ∧ p j) :
    ∃ a, Gap.Inc a ∧ ∀ i, p (a i) := by
  let f := fun n => Classical.choose (h n)
  have step (n) : n < f n ∧ p (f n) := Classical.choose_spec (h n)
  let a := fun i => Nat.rec (motive:=fun _ => Nat) (f 0) (fun _ y => f y) i
  refine ⟨a,?_,?_⟩
  · intro i j l
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with e|lt
      · subst i; exact (step _).1
      exact Nat.lt_trans (ih lt) (step _).1
  intro i
  cases i <;> exact (step _).2

namespace Gap
variable {X : Type u} (S : Gap X)

theorem unboundedOrigin {O : Pool X} (src : S.Origins O) (f : Nat → X)
    (bad : S.Bad f) (idx : Nat → Nat) (mem : ∀ n, O (idx n) (f n)) :
    ∀ k, ∃ b, ∀ n, b ≤ n → k < idx n := by
  classical
  have finite (i : Nat) : ∃ b, ∀ n, b ≤ n → idx n ≠ i := by
    apply Classical.byContradiction
    intro no
    have wide : ∀ n, ∃ j, n < j ∧ idx j = i := by
      intro n
      apply Classical.byContradiction
      intro notWide
      exact no ⟨n+1,fun j h e => notWide ⟨j,h,e⟩⟩
    obtain ⟨a,inc,pa⟩ := cofinalSubseq wide
    apply src.small i (fun j => f (a j)) _ (fun j k jk => bad _ _ (inc j k jk))
    intro j
    exact (pa j) ▸ mem (a j)
  intro k
  induction k with
  | zero =>
    obtain ⟨b,h⟩ := finite 0
    exact ⟨b,fun n l => Nat.pos_of_ne_zero (h n l)⟩
  | succ k ih =>
    obtain ⟨a,la⟩ := ih
    obtain ⟨b,lb⟩ := finite (k+1)
    refine ⟨max a b,?_⟩
    intro n hn
    have one := la n (by omega)
    have two := lb n (by omega)
    omega

theorem incOrigins {O : Pool X} (src : S.Origins O) (f : Nat → X)
    (bad : S.Bad f) (idx : Nat → Nat) (mem : ∀ n, O (idx n) (f n)) :
    ∃ a, Inc a ∧ Inc (fun i => idx (a i)) := by
  have unb := S.unboundedOrigin src f bad idx mem
  let next := fun i => max (i+1) (Classical.choose (unb (idx i)))
  have step (i) : i < next i ∧ idx i < idx (next i) :=
    ⟨Nat.le_max_left _ _,Classical.choose_spec (unb (idx i)) _ (Nat.le_max_right _ _)⟩
  let a := fun i => Nat.rec (motive:=fun _ => Nat) 0 (fun _ n => next n) i
  have h (i j) (lt : i < j) : a i < a j ∧ idx (a i) < idx (a j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with e|l
      · subst i; exact step _
      exact ⟨Nat.lt_trans (ih l).1 (step _).1,Nat.lt_trans (ih l).2 (step _).2⟩
  exact ⟨a,fun i j l => (h i j l).1,fun i j l => (h i j l).2⟩

def BadUnion (P : Pool X) := ∃ f, S.Bad f ∧ ∀ n, ∃ i, P i (f n)

theorem indexBad {O P : Pool X} (src : S.Origins O)
    (mem : ∀ i x, P i x → O i x) (bad : S.BadUnion P) : S.HasRun P := by
  obtain ⟨f,hf,m⟩ := bad
  let idx := fun n => Classical.choose (m n)
  have hm (n) : P (idx n) (f n) := Classical.choose_spec (m n)
  obtain ⟨a,inc,inc'⟩ := S.incOrigins src f hf idx (fun n => mem _ _ (hm n))
  exact ⟨fun n => (idx (a n), f (a n)), inc', fun i j l => hf _ _ (inc i j l),
    fun n => hm (a n)⟩

def StepBad := ∀ f, S.Bad f → S.BadUnion (fun i y => S.G (f i) y)

theorem liveFree {O : Pool X} (src : S.Origins O) (step : S.StepBad)
    {r : S.Row} (fromO : ∀ i c, r i = some c → O i c.val)
    (bad : ∀ i j a b, r i = some a → r j = some b → i < j → ¬ S.E a.val b.val)
    (abundant : ∀ n, ∃ i, n < i ∧ S.Open (r i)) :
    S.HasRun (S.offers r) := by
  obtain ⟨a,inc,op⟩ := cofinalSubseq abundant
  let f := fun i => Classical.choose (op i)
  have eq (i) : r (a i) = some (S.free (f i)) := Classical.choose_spec (op i)
  have bf : S.Bad f := fun i j l => bad _ _ _ _ (eq i) (eq j) (inc i j l)
  apply S.indexBad src
  · rintro i z ⟨c,e,l⟩
    exact src.closed (fromO _ _ e) (c.sub l)
  obtain ⟨g,bg,m⟩ := step f bf
  refine ⟨g,bg,?_⟩
  intro n
  obtain ⟨j,gap⟩ := m n
  exact ⟨a j,S.free (f j),eq j,gap⟩

theorem goodLimit {O : Pool X} (src : S.Origins O) (step : S.StepBad)
    (l : S.Row)
    (near : ∀ n, ∃ x, S.Good O x ∧ S.limits.Across x l ∧ LimitData.OnPrefix x l n)
    (unb : ∀ n, ∃ i, n < i ∧ S.limits.opened (l i)) : S.Good O l := by
  have fromO (i c) (e : l i = some c) : O i c.val := by
    obtain ⟨x,g,_,p⟩ := near i
    exact g.src i c ((p i (Nat.le_refl _)).trans e)
  have bad (i j a b) (e : l i = some a) (d : l j = some b) (lt : i < j) :
      ¬ S.E a.val b.val := by
    obtain ⟨x,g,_,p⟩ := near j
    exact g.bad i j a b ((p i (Nat.le_of_lt lt)).trans e) ((p j (Nat.le_refl _)).trans d) lt
  refine ⟨fromO,bad,?_,?_,S.liveFree src step fromO bad unb⟩
  · intro i j a b z e d lt
    obtain ⟨x,g,_,p⟩ := near j
    exact g.safe i j a b z ((p i (Nat.le_of_lt lt)).trans e) ((p j (Nat.le_refl _)).trans d) lt
  intro s h n a e
  obtain ⟨x,g,ac,p⟩ := near (s n).1
  exact g.bound s ⟨h.inc,h.bad,fun j => S.pull ac (h.mem j)⟩ n a
    ((p _ (Nat.le_refl _)).trans e)

#print axioms goodLimit

theorem Run.mono {S : Gap X} {P Q : Pool X} {s} (run : S.Run P s)
    (h : ∀ i x, P i x → Q i x) : S.Run Q s :=
  ⟨run.inc,run.bad,fun i => h _ _ (run.mem i)⟩

theorem Run.tail {S : Gap X} {P : Pool X} {s} (run : S.Run P s) (k : Nat) :
    S.Run P (fun n => s (k+n)) :=
  ⟨fun _ _ lt => run.inc _ _ (Nat.add_lt_add_left lt k),
   fun _ _ lt => run.bad _ _ (Nat.add_lt_add_left lt k),fun _ => run.mem _⟩

def Eligible (P : Pool X) (i : Nat) (x : X) := ∃ s, S.Run P s ∧ s 0 = (i,x)

theorem Eligible.mem {S : Gap X} {P : Pool X} {i x} (e : S.Eligible P i x) : P i x := by
  obtain ⟨s,h,e⟩ := e
  have m := h.mem 0
  rw [e] at m
  exact m

theorem Eligible.mono {S : Gap X} {P Q : Pool X} {i x} (e : S.Eligible P i x)
    (h : ∀ k y, P k y → Q k y) : S.Eligible Q i x := by
  obtain ⟨s,h',e⟩ := e
  exact ⟨s,h'.mono h,e⟩

def after (P : Pool X) (i : Nat) (x : X) : Pool X :=
  fun j y => P j y ∧ i < j ∧ ¬ S.E x y

theorem Eligible.afterRun {S : Gap X} {P : Pool X} {i x} (e : S.Eligible P i x) :
    S.HasRun (S.after P i x) := by
  obtain ⟨s,h,e⟩ := e
  refine ⟨_,(h.tail 1).inc,(h.tail 1).bad,?_⟩
  intro n
  have l := h.inc 0 (1+n) (by omega)
  have b := h.bad 0 (1+n) (by omega)
  dsimp at l b
  rw [e] at l b
  exact ⟨h.mem _,l,b⟩

def Least (P : Pool X) (i : Nat) (x : X) :=
  S.Eligible P i x ∧ ∀ j y, S.Eligible P j y → S.V x y

def FreeOrBad (c : Nat → S.Cell) := (∀ n, S.Open (some (c n))) ∨
  S.BadUnion (fun i y => (c i).allow y)

def filtered (P : Pool X) (c : Nat → S.Cell) (n : Nat) : Pool X :=
  fun i x => P i x ∧ ∀ j, j < n → ¬ S.E (c j).val x

structure Plan (P : Pool X) (k : Nat → Nat) (c : Nat → S.Cell) : Prop where
  inc : Inc k
  mem : ∀ i, P (k i) (c i).val
  bad : ∀ i j, i < j → ¬ S.E (c i).val (c j).val
  safe : ∀ i j z, i < j → (c j).allow z → ¬ S.E (c i).val z
  localBound : ∀ i z, (c i).allow z → S.Eligible (S.filtered P c i) (k i) z →
    S.V (c i).val z
  firstOpen : S.Open (some (c 0))
  supply : S.FreeOrBad c

def Solved (P : Pool X) := ∃ k c, S.Plan P k c

theorem Plan.eligible {S : Gap X} {P : Pool X} {k c} (h : S.Plan P k c) (n) :
    S.Eligible P (k n) (c n).val := by
  have run : S.Run P (fun i => (k i,(c i).val)) := ⟨h.inc,h.bad,h.mem⟩
  exact ⟨_,run.tail n,rfl⟩

def cons {A : Type u} (x : A) (c : Nat → A) : Nat → A
  | 0 => x
  | n+1 => c n

theorem prepend {P : Pool X} {i x} (least : S.Least P i x)
    (sol : S.Solved (S.after P i x)) : S.Solved P := by
  obtain ⟨k,c,h⟩ := sol
  have smallest (j) : S.V x (c j).val :=
    least.2 _ _ ((h.eligible j).mono (fun _ _ m => m.1))
  refine ⟨cons i k,cons (S.free x) c,?_,?_,?_,?_,?_,⟨x,rfl⟩,?_⟩
  · intro a b l
    cases b with
    | zero => omega
    | succ b =>
      cases a with
      | zero => exact (h.mem b).2.1
      | succ a => exact h.inc _ _ (Nat.lt_of_succ_lt_succ l)
  · intro j
    cases j with
    | zero => exact least.1.mem
    | succ j => exact (h.mem j).1
  · intro a b l
    cases b with
    | zero => omega
    | succ b =>
      cases a with
      | zero => exact (h.mem b).2.2
      | succ a => exact h.bad _ _ (Nat.lt_of_succ_lt_succ l)
  · intro a b z l g
    cases b with
    | zero => omega
    | succ b =>
      cases a with
      | zero => exact fun e => (h.mem b).2.2 (S.absorb e ((c b).sub g) (smallest b))
      | succ a => exact h.safe _ _ z (Nat.lt_of_succ_lt_succ l) g
  · intro n z g el
    cases n with
    | zero => exact least.2 _ _ (el.mono fun _ _ m => m.1)
    | succ n =>
      apply h.localBound n z g
      obtain ⟨s,r,e⟩ := el
      refine ⟨s,⟨r.inc,r.bad,?_⟩,e⟩
      intro j
      have eq : (s 0).1 = k n := congrArg Prod.fst e
      have low : i < (s j).1 := by
        cases j with
        | zero => rw [eq]; exact (h.mem n).2.1
        | succ j =>
          have l : (s 0).1 < (s (j+1)).1 := r.inc 0 _ (by omega)
          rw [eq] at l
          exact Nat.lt_trans (h.mem n).2.1 l
      exact ⟨⟨(r.mem j).1, low, (r.mem j).2 0 (by omega)⟩,
        fun a l => (r.mem j).2 (a+1) (Nat.succ_lt_succ l)⟩
  rcases h.supply with all|⟨f,bf,m⟩
  · left
    intro j
    cases j with
    | zero => exact ⟨x,rfl⟩
    | succ j => exact all j
  right
  refine ⟨f,bf,?_⟩
  intro n
  obtain ⟨j,hj⟩ := m n
  exact ⟨j+1,hj⟩

#print axioms prepend

def Desc (x : Nat → X) := ∀ i j, i < j → ¬ S.V (x i) (x j)

/-- Select a subsequence and permissions for a descending tail. -/
def Select := ∀ f, S.Desc f → ∃ a c, Inc a ∧
  (∀ i, (c i : S.Cell).val = f (a i)) ∧
  (∀ i j z, i < j → (c j).allow z → ¬ S.E (c i).val z) ∧
  S.Open (some (c 0)) ∧ S.FreeOrBad c

theorem noLeast {O P : Pool X} (src : S.Origins O) (sub : ∀ i x, P i x → O i x)
    (select : S.Select) (live : S.HasRun P) (no : ¬ ∃ i x, S.Least P i x) :
    S.Solved P := by
  classical
  let good := fun a : Item X => S.Eligible P a.1 a.2 ∧
    ∀ i x, S.Eligible P i x → ¬ S.V a.2 x → S.mass a.2 ≤ S.mass x
  -- Minimize mass in a nonempty lower cut of all eligible next items.
  have pick (cut : X → Prop) (down : ∀ x y, cut x → S.V y x → cut y)
      (ex : ∃ i x, S.Eligible P i x ∧ cut x) : ∃ a, good a ∧ cut a.2 := by
    obtain ⟨j,y,ey,cy⟩ := ex
    let q := fun n => ∃ i x, S.Eligible P i x ∧ cut x ∧ S.mass x = n
    obtain ⟨n,⟨i,x,e,c,eq⟩,mn⟩ := leastWitness (p:=q) ⟨_,j,y,ey,cy,rfl⟩
    refine ⟨(i,x),⟨e,?_⟩,c⟩
    intro k z ez ne
    have cz := down x z c ((S.cmp x z).resolve_left ne)
    exact eq.symm ▸ mn _ ⟨k,z,ez,cz,rfl⟩
  have first : ∃ a, good a := by
    obtain ⟨s,h⟩ := live
    obtain ⟨a,ha,_⟩ := pick (fun _ => True) (fun _ _ _ _ => trivial)
      ⟨(s 0).1,(s 0).2,⟨s,h,rfl⟩,trivial⟩
    exact ⟨a,ha⟩
  have smaller (a : Subtype good) : ∃ b : Subtype good, ¬ S.V a.val.2 b.val.2 := by
    have ex : ∃ i x, S.Eligible P i x ∧ ¬ S.V a.val.2 x := by
      apply Classical.byContradiction
      intro none'
      apply no
      exact ⟨_,_,a.property.1,fun i x e => Classical.byContradiction
        fun n => none' ⟨i,x,e,n⟩⟩
    obtain ⟨b,hb,l⟩ := pick (fun x => ¬ S.V a.val.2 x)
      (fun _ _ neg v w => neg (S.vt w v)) ex
    exact ⟨⟨b,hb⟩,l⟩
  let t := fun i => Nat.rec (motive:=fun _ => Subtype good)
    ⟨first.choose,first.choose_spec⟩ (fun _ a => (smaller a).choose) i
  let f := fun n => (t n).val.2
  let idx := fun n => (t n).val.1
  have d (j) : ¬ S.V (f j) (f (j+1)) := (smaller (t j)).choose_spec
  have dec : S.Desc f := by
    intro i j l
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with eq|lt
      · subst i; exact d j
      exact fun v => ih lt (S.vt v ((S.cmp _ _).resolve_left (d j)))
  have bad : S.Bad f := fun i j l e => dec i j l (S.sound e)
  obtain ⟨b,ib,ib'⟩ := S.incOrigins src f bad idx
    (fun n => sub _ _ (t n).property.1.mem)
  obtain ⟨a,c,ia,eq,safe,op,sup⟩ :=
    select (fun i => f (b i)) (fun i j l => dec _ _ (ib _ _ l))
  refine ⟨fun i => idx (b (a i)),c,fun _ _ l => ib' _ _ (ia _ _ l),?_,?_,safe,?_,op,sup⟩
  · intro i
    rw [eq i]
    exact (t _).property.1.mem
  · intro i j l
    rw [eq i,eq j]
    exact bad _ _ (ib _ _ (ia _ _ l))
  · intro i z al el
    have lt := S.fall ((c i).sub al)
    rw [eq i] at lt
    rw [eq i]
    apply Classical.byContradiction
    intro ne
    exact Nat.not_lt_of_le ((t (b (a i))).property.2 _ _
      (el.mono (fun _ _ m => m.1)) ne) lt

#print axioms noLeast

theorem solve {O P : Pool X} (src : S.Origins O) (sub : ∀ i x, P i x → O i x)
    (select : S.Select) (live : S.HasRun P) : S.Solved P := by
  classical
  apply Classical.byContradiction
  intro unsolved
  let stuck := fun Q : Pool X => (∀ i x, Q i x → O i x) ∧ S.HasRun Q ∧ ¬ S.Solved Q
  have ex (q : Subtype stuck) : ∃ a : Item X, S.Least q.val a.1 a.2 := by
    apply Classical.byContradiction
    intro no
    apply q.property.2.2
    apply S.noLeast src q.property.1 select q.property.2.1
    rintro ⟨i,x,l⟩
    exact no ⟨(i,x),l⟩
  let first := fun q => (ex q).choose
  have l (q) : S.Least q.val (first q).1 (first q).2 := (ex q).choose_spec
  let next := fun q : Subtype stuck =>
    (⟨S.after q.val (first q).1 (first q).2,fun i x m => q.property.1 i x m.1,
       (l q).1.afterRun,fun solved => q.property.2.2 (S.prepend (l q) solved)⟩ : Subtype stuck)
  let t := fun n => Nat.rec (motive:=fun _ => Subtype stuck)
    ⟨P,sub,live,unsolved⟩ (fun _ q => next q) n
  let k := fun n => (first (t n)).1
  let f := fun n => (first (t n)).2
  have least (i) : S.Least (t i).val (k i) (f i) := l (t i)
  have shrink (n i x) (h : (t (n+1)).val i x) : (t n).val i x ∧ k n < i ∧ ¬ S.E (f n) x := h
  have nested (i j) (le : i ≤ j) (n x) : (t j).val n x → (t i).val n x := by
    induction j with
    | zero =>
      have := Nat.eq_zero_of_le_zero le
      subst i; exact id
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le le with e|lt
      · subst i; exact id
      exact fun h => ih (Nat.le_of_lt_succ lt) (shrink _ _ _ h).1
  have adj (i j) (lt : i < j) : k i < k j ∧ ¬ S.E (f i) (f j) :=
    (shrink i _ _ (nested (i+1) j lt _ _ (least j).1.mem)).2
  have low (i j) (lt : i < j) : S.V (f i) (f j) :=
    (least i).2 _ _ ((least j).1.mono (nested i j (Nat.le_of_lt lt)))
  apply unsolved
  refine ⟨k,fun n => S.free (f n),fun _ _ lt => (adj _ _ lt).1,
    fun i => nested 0 i (Nat.zero_le _) _ _ (least i).1.mem,
    fun _ _ lt => (adj _ _ lt).2,?_,?_,⟨_,rfl⟩,Or.inl (fun _ => ⟨_,rfl⟩)⟩
  · intro i j z lt al e
    exact (adj i j lt).2 (S.absorb e al (low i j lt))
  intro i z _ el
  apply (least i).2 (k i) z
  obtain ⟨s,r,e⟩ := el
  refine ⟨s,⟨r.inc,r.bad,?_⟩,e⟩
  intro n
  have kn : k i ≤ (s n).1 := by
    have eq : (s 0).1 = k i := by rw [e]
    cases n with
    | zero => exact Nat.le_of_eq eq.symm
    | succ n => rw [← eq]; exact Nat.le_of_lt (r.inc _ _ (Nat.zero_lt_succ _))
  have build (j) (le : j ≤ i) : (t j).val (s n).1 (s n).2 := by
    induction j with
    | zero => exact (r.mem n).1
    | succ j ih =>
      exact ⟨ih (by omega),Nat.lt_of_lt_of_le (adj j i le).1 kn,(r.mem n).2 j le⟩
  exact build i (Nat.le_refl _)

#print axioms solve

/-- A selected row before restoring the saved prefix. Its lower bound
is conditional on membership of the test stream in the selecting pool. -/
structure Piece (P : Pool X) (r : S.Row) (k : Nat) : Prop where
  src : ∀ i c, r i = some c → P i c.val
  bad : ∀ i j a b, r i = some a → r j = some b → i < j → ¬ S.E a.val b.val
  safe : ∀ i j a b z, r i = some a → r j = some b → i < j → b.allow z → ¬ S.E a.val z
  bound : ∀ s, S.Run (S.offers r) s → S.Run P s →
    ∀ n a, r (s n).1 = some a → S.V a.val (s n).2
  live : S.HasRun (S.offers r)
  first : S.Open (r k)
  lower : ∀ i c, r i = some c → k ≤ i

theorem piece {O P : Pool X} (src : S.Origins O) (step : S.StepBad)
    (sub : ∀ i x, P i x → O i x) (sol : S.Solved P) :
    ∃ r k, S.Piece P r k := by
  classical
  obtain ⟨k,c,plan⟩ := sol
  let r := fun i => if h : ∃ j, k j = i then some (c h.choose) else none
  have atK (j) : r (k j) = some (c j) := by
    have ex : ∃ i, k i = k j := ⟨j,rfl⟩
    have eq := ex.choose_spec
    have uniq : ex.choose = j := by
      rcases Nat.lt_trichotomy ex.choose j with l|e|l
      · exact False.elim ((Nat.ne_of_lt (plan.inc _ _ l)) eq)
      · exact e
      · exact False.elim ((Nat.ne_of_lt (plan.inc _ _ l)) eq.symm)
    simp only [r,dif_pos ex,uniq]
  have loc (i a) (e : r i = some a) : ∃ j, k j = i ∧ c j = a := by
    by_cases ex : ∃ j, k j = i
    · simp only [r,dif_pos ex,Option.some.injEq] at e
      exact ⟨_,ex.choose_spec,e⟩
    simp [r,ex] at e
  have back (i j) (l : k i < k j) : i < j := by
    rcases Nat.lt_trichotomy i j with v|v|v
    · exact v
    · subst i; exact False.elim (Nat.lt_irrefl _ l)
    exact False.elim (Nat.lt_asymm l (plan.inc _ _ v))
  have mem (i a) (e : r i = some a) : P i a.val := by
    obtain ⟨j,rfl,rfl⟩ := loc i a e
    exact plan.mem j
  have bad (i j a b) (e : r i = some a) (d : r j = some b) (l : i < j) :
      ¬ S.E a.val b.val := by
    obtain ⟨u,rfl,rfl⟩ := loc i a e
    obtain ⟨v,rfl,rfl⟩ := loc j b d
    exact plan.bad _ _ (back _ _ l)
  have safe (i j a b z) (e : r i = some a) (d : r j = some b) (l : i < j) :
      b.allow z → ¬ S.E a.val z := by
    obtain ⟨u,rfl,rfl⟩ := loc i a e
    obtain ⟨v,rfl,rfl⟩ := loc j b d
    exact plan.safe _ _ _ (back _ _ l)
  have fromO (i a) (e : r i = some a) := sub _ _ (mem i a e)
  refine ⟨r,k 0,mem,bad,safe,?_,?_,?_,?_⟩
  · intro s run pool n a ea
    obtain ⟨i,ki,rfl⟩ := loc _ _ ea
    obtain ⟨b,eb,al⟩ := run.mem n
    rw [ea] at eb
    cases eb
    apply plan.localBound i _ al
    refine ⟨_,⟨(run.tail n).inc,(run.tail n).bad,?_⟩,?_⟩
    · intro j
      refine ⟨pool.mem (n+j),?_⟩
      intro u lt
      obtain ⟨d,ed,g⟩ := run.mem (n+j)
      have le : (s n).1 ≤ (s (n+j)).1 := by
        cases j with
        | zero => exact Nat.le_refl _
        | succ j => exact Nat.le_of_lt (run.inc n (n+(j+1)) (by omega))
      rw [← ki] at le
      exact safe _ _ _ _ _ (atK u) ed (Nat.lt_of_lt_of_le (plan.inc _ _ lt) le) g
    · dsimp; rw [ki]
  · rcases plan.supply with op|⟨f,bf,mf⟩
    · apply S.liveFree src step fromO bad
      have le (j) : j ≤ k j := by
        induction j with
        | zero => exact Nat.zero_le _
        | succ j ih => exact Nat.lt_of_le_of_lt ih (plan.inc j (j+1) (by omega))
      intro n
      refine ⟨k (n+1),le (n+1),?_⟩
      rw [atK]; exact op _
    apply S.indexBad src
    · rintro i x ⟨a,e,h⟩
      exact src.closed (fromO i a e) (a.sub h)
    refine ⟨f,bf,?_⟩
    intro n
    obtain ⟨j,g⟩ := mf n
    exact ⟨k j,c j,atK j,g⟩
  · rw [atK]; exact plan.firstOpen
  intro i a e
  obtain ⟨j,rfl,_⟩ := loc i a e
  cases j with
  | zero => exact Nat.le_refl _
  | succ j => exact Nat.le_of_lt (plan.inc 0 _ (Nat.zero_lt_succ _))

#print axioms piece

theorem initial {O : Pool X} (src : S.Origins O) (step : S.StepBad)
    (select : S.Select) (live : S.HasRun O) : ∃ r, S.Good O r := by
  have sub : ∀ i x, O i x → O i x := fun _ _ m => m
  obtain ⟨r,_,p⟩ := S.piece src step sub (S.solve src sub select live)
  refine ⟨r,p.src,p.bad,p.safe,?_,p.live⟩
  intro s run
  apply p.bound s run
  apply run.mono
  rintro i x ⟨a,e,g⟩
  exact src.closed (p.src i a e) (a.sub g)

def nextPool (r : S.Row) : Pool X :=
  fun i x => ∃ c, r i = some c ∧ c.allow x ∧ S.V c.val x

theorem successor {O : Pool X} (src : S.Origins O) (step : S.StepBad)
    (select : S.Select) (r : S.Row) (good : S.Good O r) :
    ∃ y, S.Good O y ∧ S.limits.Improves r y := by
  have sub : ∀ i x, S.nextPool r i x → O i x := by
    rintro i x ⟨a,ea,g,_⟩
    exact src.closed (good.src i a ea) (a.sub g)
  have liftRun (s) (h : S.Run (S.offers r) s) : S.Run (S.nextPool r) s := by
    refine ⟨h.inc,h.bad,?_⟩
    intro n
    obtain ⟨a,ea,g⟩ := h.mem n
    exact ⟨a,ea,g,good.bound s h n a ea⟩
  have live : S.HasRun (S.nextPool r) := by
    obtain ⟨s,h⟩ := good.live
    exact ⟨s,liftRun _ h⟩
  obtain ⟨t,k,p⟩ := S.piece src step sub (S.solve src sub select live)
  let y := fun i => if i < k then r i else t i
  have leftEq (i) (l : i < k) : y i = r i := if_pos l
  have rightEq (i) (l : k ≤ i) : y i = t i := if_neg (Nat.not_lt_of_le l)
  have ac : S.limits.Across r y := by
    intro i
    rcases Nat.lt_or_ge i k with l|l
    · exact Or.inl (leftEq i l).symm
    rw [rightEq i l]
    cases e : t i with
    | none => exact Or.inr (Or.inl rfl)
    | some b =>
      obtain ⟨a,d,g,v⟩ := p.src i b e
      exact Or.inr (Or.inr ⟨a,b,d,rfl,g,v⟩)
  have pivot : S.limits.Pivot r y k := by
    refine ⟨fun i l => (leftEq i l).symm,?_,?_⟩
    · intro e
      rw [rightEq k (Nat.le_refl _)] at e
      obtain ⟨x,d⟩ := p.first
      obtain ⟨a,f,g,_⟩ := p.src _ _ d
      rw [e,d] at f
      cases f
      exact Nat.lt_irrefl _ (S.fall g)
    rw [rightEq k (Nat.le_refl _)]
    exact p.first
  refine ⟨y,⟨?_,?_,?_,?_,?_⟩,ac,k,pivot⟩
  · intro i a ea
    rcases Nat.lt_or_ge i k with l|l
    · exact good.src i a ((leftEq i l).symm.trans ea)
    exact sub _ _ (p.src i a ((rightEq i l).symm.trans ea))
  · intro i j a b ea eb lt
    rcases Nat.lt_or_ge i k with l|l
    · rw [leftEq i l] at ea
      rcases Nat.lt_or_ge j k with v|v
      · rw [leftEq j v] at eb
        exact good.bad _ _ _ _ ea eb lt
      rw [rightEq j v] at eb
      obtain ⟨c,ec,g,_⟩ := p.src _ _ eb
      exact good.safe _ _ _ _ _ ea ec lt g
    rw [rightEq i l] at ea
    rw [rightEq j (by omega)] at eb
    exact p.bad _ _ _ _ ea eb lt
  · intro i j a b z ea eb lt al
    rcases Nat.lt_or_ge i k with l|l
    · rw [leftEq i l] at ea
      obtain ⟨c,ec,g⟩ := S.pull ac (i:=j) (x:=z) ⟨b,eb,al⟩
      exact good.safe _ _ _ _ _ ea ec lt g
    rw [rightEq i l] at ea
    rw [rightEq j (by omega)] at eb
    exact p.safe _ _ _ _ _ ea eb lt al
  · intro s h n a e
    have old : S.Run (S.offers r) s := h.mono (fun _ _ m => S.pull ac m)
    rcases Nat.lt_or_ge (s n).1 k with l|l
    · rw [leftEq _ l] at e
      exact good.bound s old n a e
    rw [rightEq _ l] at e
    have tail : S.Run (S.offers t) (fun j => s (n+j)) := by
      refine ⟨(h.tail n).inc,(h.tail n).bad,?_⟩
      intro j
      have le : k ≤ (s (n+j)).1 := by
        cases j with
        | zero => exact l
        | succ j => exact Nat.le_trans l (Nat.le_of_lt (h.inc n _ (by omega)))
      obtain ⟨b,d,al⟩ := h.mem (n+j)
      rw [rightEq _ le] at d
      exact ⟨b,d,al⟩
    exact p.bound _ tail ((liftRun _ old).tail n) 0 a e
  obtain ⟨s,h⟩ := p.live
  refine ⟨s,h.mono ?_⟩
  rintro i x ⟨c,ec,g⟩
  exact ⟨c,(rightEq i (p.lower i c ec)).trans ec,g⟩

theorem noBadOrigins {O : Pool X} (src : S.Origins O) (step : S.StepBad)
    (select : S.Select) : ¬ S.HasRun O :=
  fun live => S.limits.noRows (S.Good O) (S.initial src step select live)
    (S.successor src step select) (S.goodLimit src step)

#print axioms noBadOrigins

end Gap

/-- A path of positive length with restrictions only on the interior vertices. -/
inductive Path {X : Type u} (step : X → X → Prop) (p : X → Prop) : X → X → Prop where
  | one {x y} : step x y → Path step p x y
  | more {x y z} : step x y → p y → Path step p y z → Path step p x z

namespace Path

variable {X : Type u} {step : X → X → Prop} {p q : X → Prop} {x y z : X}

theorem map (h : Path step p x y) (pq : ∀ a, p a → q a) :
    Path step q x y := by
  induction h with
  | one e => exact one e
  | more e v _ ih => exact more e (pq _ v) ih

theorem append (h : Path step p x y) (mid : p y) (k : Path step p y z) :
    Path step p x z := by
  induction h with
  | one e => exact more e mid k
  | more e a _ ih => exact more e a (ih mid k)

theorem drops (mass : X → Nat) (decr : ∀ ⦃a b⦄, step a b → mass b < mass a)
    (h : Path step p x y) : mass y < mass x := by
  induction h with
  | one e => exact decr e
  | more e _ _ ih => exact Nat.lt_trans ih (decr e)

end Path

/-- Input data from section 2.1. Transitivity of E is not needed by the argument. -/
structure Problem (X : Type u) where
  E : X → X → Prop
  V : X → X → Prop
  mass : X → Nat
  step : X → X → Prop
  total : ∀ x y, V x y ∨ V y x
  trans : ∀ ⦃x y z⦄, V x y → V y z → V x z
  sound : ∀ ⦃x y⦄, E x y → V x y
  decr : ∀ ⦃x y⦄, step x y → mass y < mass x

namespace Problem

variable {X : Type u} (P : Problem X)

def Cut (x z t : X) : Prop := P.V x t ∨ P.V z t
def Before (x z : X) := Path P.step (P.Cut x z) x z
def Via (x f z : X) := P.step x f ∧
  (f = z ∨ P.Cut x z f ∧ Path P.step (P.Cut x z) f z)
def Reach (x z : X) := x = z ∨ Path P.step (fun _ => True) x z
def Absorption := ∀ ⦃v x z⦄, P.E v z → P.Before x z → P.V v x → P.E v x

def Bad (f : Nat → X) := ∀ i j, i < j → ¬ P.E (f i) (f j)
def Desc (f : Nat → X) := ∀ i j, i < j → ¬ P.V (f i) (f j)
def Small := ∀ x f, (∀ i, P.Reach x (f i)) → ¬ P.Bad f
def Images := ∀ f, P.Bad f → ∃ g, P.Bad g ∧ ∀ j, ∃ i, P.step (f i) (g j)
def ChoiceOfStep := ∀ f, P.Desc f → ∃ a g, Gap.Inc a ∧ P.Desc g ∧
  (∀ i, P.step (f (a i)) (g i)) ∧
  (∀ i j z, i < j → P.Via (f (a j)) (g j) z → ¬ P.E (f (a i)) z)

theorem combine {x y z} (v : P.V x y) (b : P.Before y z) {u}
    (h : Path P.step (P.Cut x y) u y) : Path P.step (P.Cut x z) u z := by
  have a : Path P.step (P.Cut x z) u y :=
    h.map (fun _ m => Or.inl (m.elim id (P.trans v)))
  exact a.append (Or.inl v) (b.map fun _ m => m.imp_left (P.trans v))

def system (absorb : P.Absorption) : Gap X where
  E := P.E
  V := P.V
  mass := P.mass
  G := P.Before
  cmp := P.total
  vt := P.trans
  sound := P.sound
  fall := fun _ _ h => Path.drops P.mass P.decr h
  concat := fun _ _ _ a v b => P.combine v b a
  absorb := absorb

def specific (absorb : P.Absorption) (x f : X) : (P.system absorb).Cell where
  val := x
  allow := P.Via x f
  sub := by
    rintro y ⟨e,eq|⟨v,h⟩⟩
    · subst y; exact Path.one e
    exact Path.more e v h
  down := by
    rintro y z ⟨e,eq|⟨w,h⟩⟩ v b
    · subst y
      exact ⟨e,Or.inr ⟨Or.inl v,Path.map b (fun _ m => Or.imp_left (P.trans v) m)⟩⟩
    exact ⟨e,Or.inr ⟨Or.inl (w.elim id (P.trans v)),P.combine v b h⟩⟩

theorem selected (absorb : P.Absorption) (choice : P.ChoiceOfStep) :
    (P.system absorb).Select := by
  intro f dec
  obtain ⟨a,g,inc,d,steps,safe⟩ := choice f dec
  let S := P.system absorb
  let c := fun i => if i = 0 then S.free (f (a i)) else P.specific absorb (f (a i)) (g i)
  have val (i) : (c i).val = f (a i) := by
    dsimp [c]; split <;> rfl
  refine ⟨a,c,inc,val,?_,⟨_,rfl⟩,Or.inr ⟨g,?_,?_⟩⟩
  · intro i j z lt al
    rw [val]
    have e : j ≠ 0 := by omega
    simp only [c,if_neg e] at al
    exact safe i j z lt al
  · exact fun i j lt e => d i j lt (P.sound e)
  intro j
  refine ⟨j,?_⟩
  dsimp only [c]
  split
  · exact Path.one (steps j)
  exact ⟨steps j,Or.inl rfl⟩

/-- The selective gap lemma with the three hypotheses stated on actual finite paths. -/
theorem selectiveGap (small : P.Small) (absorb : P.Absorption) (images : P.Images)
    (choice : P.ChoiceOfStep) (f : Nat → X) : ¬ P.Bad f := by
  intro bad
  let S := P.system absorb
  let O := fun i => P.Reach (f i)
  have src : S.Origins O := by
    refine ⟨?_,fun i => small (f i)⟩
    intro i x y old g
    have a : Path P.step (fun _ => True) x y := Path.map g (fun _ _ => trivial)
    right
    rcases old with eq|old
    · rw [eq]; exact a
    exact old.append trivial a
  have step : S.StepBad := by
    intro v b
    obtain ⟨w,bw,m⟩ := images v b
    refine ⟨w,bw,?_⟩
    intro j
    obtain ⟨i,e⟩ := m j
    exact ⟨i,Path.one e⟩
  apply S.noBadOrigins src step (P.selected absorb choice)
  exact ⟨fun i => (i,f i),fun _ _ lt => lt,bad,fun _ => Or.inl rfl⟩

#print axioms selectiveGap

end Problem
end IHMS2
