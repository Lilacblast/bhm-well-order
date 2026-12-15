import IHMS2.SelectiveGap

/- Finite observations and the same-label lemma.
   The values may form a non-well-founded total preorder. -/
namespace IHMS2

universe u v

namespace Seq

variable {X : Type u} {Y : Type v}

def Wide (p : Nat → Prop) := ∀ n, ∃ j, n < j ∧ p j

def Thin (r : X → X → Prop) (f : Nat → X) := ∀ i j, i < j → ¬ r (f i) (f j)

def Dom (r : X → X → Prop) (a b : List X) :=
  ∀ x, x ∈ a → ∃ y, y ∈ b ∧ r x y

theorem finiteColor (a : List X) (f : X → Nat → Prop)
    (h : Wide (fun i => ∃ x, x ∈ a ∧ f x i)) : ∃ x, x ∈ a ∧ Wide (f x) := by
  classical
  induction a with
  | nil =>
    obtain ⟨_,_,_,m,_⟩ := h 0
    contradiction
  | cons x a ih =>
    by_cases w : Wide (f x)
    · exact ⟨x,List.mem_cons_self,w⟩
    have bound : ∃ n, ∀ i, n < i → ¬ f x i := by
      apply Classical.byContradiction
      intro no
      apply w
      intro n
      apply Classical.byContradiction
      intro none'
      exact no ⟨n, fun i lt fx => none' ⟨i,lt,fx⟩⟩
    obtain ⟨n,far⟩ := bound
    have sub : Wide (fun i => ∃ y, y ∈ a ∧ f y i) := by
      intro k
      obtain ⟨i,l,y,m,p⟩ := h (max k n)
      refine ⟨i,by omega,y,?_,p⟩
      rcases List.mem_cons.mp m with e|e
      · subst y; exact False.elim (far i (by omega) p)
      exact e
    obtain ⟨y,my,wy⟩ := ih sub
    exact ⟨y,List.mem_cons_of_mem _ my,wy⟩

/-- At each index choose a finite color that persists on a cofinal tail. -/
theorem diagonal (colors : Nat → List X) (r : Nat → X → Nat → Prop)
    (cover : ∀ i j, i < j → ∃ c, c ∈ colors i ∧ r i c j) :
    ∃ (a : Nat → Nat) (c : Nat → X), Gap.Inc a ∧ (∀ n, c n ∈ colors (a n)) ∧
      ∀ i j, i < j → r (a i) (c i) (a j) := by
  classical
  let T := {s : Nat → Prop // Wide s}
  let idx := fun s : T => (s.property 0).choose
  have mem (s : T) : s.val (idx s) := (s.property 0).choose_spec.2
  let tailSet := fun (s : T) (x : X) j => s.val j ∧ idx s < j ∧ r (idx s) x j
  have supply (s : T) : ∃ x, x ∈ colors (idx s) ∧ Wide (tailSet s x) := by
    apply finiteColor
    intro n
    obtain ⟨j,hj,mj⟩ := s.property (max n (idx s))
    obtain ⟨c,mc,rc⟩ := cover (idx s) j (by omega)
    exact ⟨j,by omega,c,mc,mj,by omega,rc⟩
  let color := fun s => (supply s).choose
  let next := fun s => (⟨tailSet s (color s),(supply s).choose_spec.2⟩ : T)
  let t := fun n => Nat.rec (motive:=fun _ => T)
    ⟨fun _ => True,fun k => ⟨k+1,by omega,trivial⟩⟩ (fun _ s => next s) n
  have shrink (i j) (h : (t (i+1)).val j) :
      (t i).val j ∧ idx (t i) < j ∧ r (idx (t i)) (color (t i)) j := h
  have nested (i j) (le : i ≤ j) : (t i).val (idx (t j)) := by
    suffices ∀ k, (t j).val k → (t i).val k from this _ (mem (t j))
    induction j with
    | zero =>
      have := Nat.eq_zero_of_le_zero le
      subst i; exact fun _ h => h
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le le with e|lt
      · subst i; exact fun _ h => h
      exact fun k h => ih (Nat.le_of_lt_succ lt) k (shrink j k h).1
  exact ⟨fun i => idx (t i),fun i => color (t i),
    fun i j l => (shrink i _ (nested (i+1) j l)).2.1,
    fun i => (supply (t i)).choose_spec.1,
    fun i j l => (shrink i _ (nested (i+1) j l)).2.2⟩

theorem noBadDom {r : X → X → Prop} (a : Nat → List X)
    (w : ∀ f, (∀ i, ∃ j, f i ∈ a j) → ¬ Thin r f) : ¬ Thin (Dom r) a := by
  classical
  intro bad
  let p := fun (_ : Nat) x j => ∀ y, y ∈ a j → ¬ r x y
  have cover (i j) (lt : i < j) : ∃ x, x ∈ a i ∧ p i x j := by
    apply Classical.byContradiction
    intro no
    apply bad _ _ lt
    intro x mx
    apply Classical.byContradiction
    intro none'
    exact no ⟨x,mx,fun y my rel => none' ⟨y,my,rel⟩⟩
  obtain ⟨b,f,_,m,h⟩ := diagonal a p cover
  exact w f (fun i => ⟨_,m i⟩) (fun i j lt => h i j lt _ (m j))

#print axioms noBadDom

theorem split (q : Nat → Prop) :
    ∃ a, Gap.Inc a ∧ ((∀ i, q (a i)) ∨ (∀ i, ¬ q (a i))) := by
  classical
  let f := fun (b : Bool) n => if b then q n else ¬ q n
  have h : Wide (fun i => ∃ b, b ∈ [true,false] ∧ f b i) := by
    intro n
    refine ⟨n+1,by omega,?_⟩
    by_cases p : q (n+1)
    · exact ⟨true,by simp,p⟩
    exact ⟨false,by simp,p⟩
  obtain ⟨b,_,w⟩ := finiteColor _ f h
  obtain ⟨a,ia,pa⟩ := cofinalSubseq w
  cases b with
  | false => exact ⟨a,ia,Or.inr pa⟩
  | true => exact ⟨a,ia,Or.inl pa⟩

theorem pairs (r : Nat → Nat → Prop) : ∃ a, Gap.Inc a ∧
    ((∀ i j, i < j → r (a i) (a j)) ∨ (∀ i j, i < j → ¬ r (a i) (a j))) := by
  classical
  let f := fun i (b : Bool) j => if b then r i j else ¬ r i j
  have h : ∀ i j, i < j → ∃ b, b ∈ [true,false] ∧ f i b j := by
    intro i j _
    by_cases p : r i j
    · exact ⟨true,by simp,p⟩
    exact ⟨false,by simp,p⟩
  obtain ⟨a,b,ia,_,cover⟩ := diagonal (fun _ => [true,false]) f h
  obtain ⟨d,inc,hd⟩ := split (fun n => b n = true)
  refine ⟨fun i => a (d i),fun i j l => ia _ _ (inc _ _ l),?_⟩
  rcases hd with pos|neg
  · left
    intro i j l
    have v := cover _ _ (inc i j l)
    rw [pos i] at v
    exact v
  right
  intro i j l
  have v := cover _ _ (inc i j l)
  have e : b (d i) = false := Bool.eq_false_iff.mpr (neg i)
  rw [e] at v
  exact v

theorem rising {r : X → X → Prop} {f : Nat → X}
    (w : ∀ a, Gap.Inc a → ¬ Thin r (fun i => f (a i))) :
    ∃ a, Gap.Inc a ∧ ∀ i j, i < j → r (f (a i)) (f (a j)) := by
  obtain ⟨a,ia,h⟩ := pairs (fun i j => r (f i) (f j))
  exact ⟨a,ia,h.resolve_right (w a ia)⟩

theorem product {r : X → X → Prop} {s : Y → Y → Prop}
    {f : Nat → X} {g : Nat → Y}
    (w : ∀ a, Gap.Inc a → ¬ Thin r (fun i => f (a i)))
    (v : ∀ a, Gap.Inc a → ¬ Thin s (fun i => g (a i))) :
    ∃ i j, i < j ∧ r (f i) (f j) ∧ s (g i) (g j) := by
  obtain ⟨a,ia,up⟩ := rising w
  apply Classical.byContradiction
  intro no
  exact v a ia (fun i j l h => no ⟨_,_,ia i j l,up i j l,h⟩)

end Seq

#print axioms Seq.product

structure Scale (D : Type v) where
  le : D → D → Prop
  total : ∀ x y, le x y ∨ le y x
  trans : ∀ ⦃x y z⦄, le x y → le y z → le x z

namespace Scale

variable {D : Type v} (L : Scale D)

theorem refl (x) : L.le x x := (L.total x x).elim id id

noncomputable def meet (x y : D) : D := by
  classical
  exact if L.le x y then x else y

theorem lo (x y) : L.le (L.meet x y) x ∧ L.le (L.meet x y) y := by
  unfold meet; split
  · exact ⟨L.refl _,by assumption⟩
  · exact ⟨(L.total _ _).resolve_left (by assumption),L.refl _⟩

theorem below {x y z} (a : L.le x y) (b : L.le x z) : L.le x (L.meet y z) := by
  unfold meet; split <;> assumption

def coord (a b : D × D) := L.le a.1 b.1 ∧ L.le a.2 b.2

structure Restore (ρ : D → D) : Prop where
  mono : ∀ ⦃x y⦄, L.le x y → L.le (ρ x) (ρ y)
  up : ∀ x, L.le x (ρ x)

noncomputable def carry (x : D) (ρ : D → D) (a : D × D) : D × D :=
  (L.meet x (ρ a.1),ρ a.2)

theorem carryMono {x y ρ a b} (good : L.Restore ρ) (xy : L.le x y)
    (ab : L.coord a b) : L.coord (L.carry x ρ a) (L.carry y ρ b) :=
  ⟨L.below (L.trans (L.lo _ _).1 xy) (L.trans (L.lo _ _).2 (good.mono ab.1)),
    good.mono ab.2⟩

end Scale

/-- Only finite coordinate data are used. Coordinate one is the minimum
on the path, coordinate two is the terminal word at the point. -/
structure Observations (X : Type u) (D : Type v) where
  L : Scale D
  value : X → D
  points : X → List (D × D)
  mass : X → Nat
  step : X → X → Prop
  decr : ∀ ⦃x y⦄, step x y → mass y < mass x
  ne : ∀ ⦃x y⦄, step x y → L.le (value x) (value y) → ¬ L.le (value y) (value x)
  cap : ∀ ⦃x a⦄, a ∈ points x → L.le a.1 (value x)

namespace Observations

variable {X : Type u} {D : Type v} (O : Observations X D)

def token (x) := (O.value x,O.value x)
def All (x) (q) := q = O.token x ∨ q ∈ O.points x
def V (x y : X) := O.L.le (O.value x) (O.value y)
def E (x y) := O.V x y ∧ Seq.Dom O.L.coord (O.points x) (O.points y)

def problem : Problem X where
  E := O.E
  V := O.V
  mass := O.mass
  step := O.step
  total := fun _ _ => O.L.total _ _
  trans := fun _ _ _ a b => O.L.trans a b
  sound := fun _ _ h => h.1
  decr := O.decr

def Lifts (x y : X) (ρ : D → D) :=
  ∀ a, O.All y a → O.L.carry (O.value x) ρ a ∈ O.points x

def Links := ∀ x y, O.step x y → ∃ ρ, O.L.Restore ρ ∧ O.Lifts x y ρ

def RangeBound := ∀ x y, O.step x y → ¬ O.V y x →
  ∀ a, a ∈ O.points y → O.L.le (O.value x) a.1 → ¬ O.L.le (O.value y) a.2

/-- A single restoration map suffices for every countable test family.
There is one representative per first point, with repetitions allowed. -/
def Covers := ∀ f : Nat → X, ∃ (ρ : D → D) (ks : Nat → List X), O.L.Restore ρ ∧
  (∀ i y, y ∈ ks i → O.step (f i) y ∧ O.Lifts (f i) y ρ) ∧
  (∀ i a, a ∈ O.points (f i) →
    ∃ y, y ∈ ks i ∧ ∃ b, O.All y b ∧ a = O.L.carry (O.value (f i)) ρ b)

def InImages (f : Nat → X) (x : X) := ∃ i, O.step (f i) x

def Recovery := ∀ f, (∀ g, (∀ j, O.InImages f (g j)) → ¬ Seq.Thin O.V g) →
  ¬ Seq.Thin O.V f

def AtMass (n : Nat) (x : D) := ∃ t, O.mass t ≤ n ∧
  (x = O.value t ∨ ∃ q, q ∈ O.points t ∧ (x = q.1 ∨ x = q.2))

def Bounded := ∀ n f, (∀ i, O.AtMass n (f i)) → ¬ Seq.Thin O.L.le f

theorem allMatch {x y} (matchXY : O.E x y) {a} (ha : O.All x a) :
    ∃ b, O.All y b ∧ O.L.coord a b := by
  rcases ha with eq|m
  · subst a; exact ⟨_,Or.inl rfl,matchXY.1,matchXY.1⟩
  obtain ⟨b,hb,w⟩ := matchXY.2 _ m
  exact ⟨b,Or.inr hb,w⟩

theorem boundedSmall (bounded : O.Bounded) : O.problem.Small := by
  intro x f h
  have bound (i) : O.mass (f i) ≤ O.mass x := by
    rcases h i with eq|p
    · rw [eq]; exact Nat.le_refl _
    exact Nat.le_of_lt (p.drops _ O.decr)
  have vals (a : Nat → Nat) (_ : Gap.Inc a) : ¬ Seq.Thin O.V (fun i => f (a i)) :=
    bounded (O.mass x) (fun i => O.value (f (a i)))
      (fun i => ⟨_,bound _,Or.inl rfl⟩)
  have sets (a : Nat → Nat) (_ : Gap.Inc a) :
      ¬ Seq.Thin (Seq.Dom O.L.coord) (fun i => O.points (f (a i))) := by
    apply Seq.noBadDom
    intro q mem
    have first (b : Nat → Nat) (_ : Gap.Inc b) :
        ¬ Seq.Thin O.L.le (fun i => (q (b i)).1) := by
      apply bounded (O.mass x)
      intro i
      obtain ⟨j,m⟩ := mem (b i)
      exact ⟨_,bound (a j),Or.inr ⟨_,m,Or.inl rfl⟩⟩
    have last (b : Nat → Nat) (_ : Gap.Inc b) :
        ¬ Seq.Thin O.L.le (fun i => (q (b i)).2) := by
      apply bounded (O.mass x)
      intro i
      obtain ⟨j,m⟩ := mem (b i)
      exact ⟨_,bound (a j),Or.inr ⟨_,m,Or.inr rfl⟩⟩
    obtain ⟨i,j,lt,l,r⟩ := Seq.product (f:=fun i => (q i).1) (g:=fun i => (q i).2) first last
    exact fun bad => bad i j lt ⟨l,r⟩
  obtain ⟨i,j,lt,l,r⟩ := Seq.product (f:=f) (g:=fun i => O.points (f i)) vals sets
  exact fun bad => bad i j lt ⟨l,r⟩

#print axioms boundedSmall

theorem liftAlong (links : O.Links) {t d : D} {x y : X}
    (path : Path O.step (fun z => O.L.le t (O.value z)) x y)
    (tx : O.L.le t (O.value x)) {a} (m : a ∈ O.points y)
    (ta : O.L.le t a.1) (da : O.L.le d a.2) :
    ∃ b, b ∈ O.points x ∧ O.L.le t b.1 ∧ O.L.le d b.2 := by
  have one {p q} (step : O.step p q) (tp : O.L.le t (O.value p))
      {b} (mb : b ∈ O.points q) (tb : O.L.le t b.1) (db : O.L.le d b.2) :
      ∃ c, c ∈ O.points p ∧ O.L.le t c.1 ∧ O.L.le d c.2 := by
    obtain ⟨ρ,h,l⟩ := links _ _ step
    exact ⟨_,l _ (Or.inr mb),O.L.below tp (O.L.trans tb (h.up _)),O.L.trans db (h.up _)⟩
  induction path with
  | one e => exact one e tx m ta da
  | more e v _ ih =>
    obtain ⟨b,mb,tb,db⟩ := ih v m
    exact one e tx mb tb db

theorem absorption (links : O.Links) : O.problem.Absorption := by
  intro v x z e path vx
  refine ⟨vx,?_⟩
  intro a ma
  obtain ⟨b,mb,ab⟩ := e.2 _ ma
  have lower : O.L.le a.1 (O.value x) := O.L.trans (O.cap ma) vx
  have lim : O.L.le a.1 (O.value z) := O.L.trans (O.cap ma) e.1
  have p : Path O.step (fun w => O.L.le a.1 (O.value w)) x z :=
    Path.map path (fun _ h => h.elim (O.L.trans lower) (O.L.trans lim))
  obtain ⟨c,mc,t,d⟩ := O.liftAlong links p lower mb ab.1 ab.2
  exact ⟨c,mc,t,d⟩

theorem images (covers : O.Covers) (recov : O.Recovery) : O.problem.Images := by
  classical
  intro f bad
  apply Classical.byContradiction
  intro no
  have v (a : Nat → Nat) (_ : Gap.Inc a) : ¬ Seq.Thin O.V (fun i => f (a i)) := by
    apply recov
    intro g mem b
    apply no
    refine ⟨g,fun i j lt e => b _ _ lt e.1,?_⟩
    intro j
    obtain ⟨i,u⟩ := mem j
    exact ⟨a i,u⟩
  obtain ⟨ρ,ks,hρ,liftK,onto⟩ := covers f
  have dom (a : Nat → Nat) (_ : Gap.Inc a) :
      ¬ Seq.Thin (Seq.Dom O.E) (fun i => ks (a i)) := by
    apply Seq.noBadDom
    intro g mem b
    apply no
    refine ⟨g,b,?_⟩
    intro j
    obtain ⟨i,m⟩ := mem j
    exact ⟨a i,(liftK _ _ m).1⟩
  obtain ⟨i,j,lt,low,matchK⟩ := Seq.product (f:=f) (g:=ks) v dom
  apply bad i j lt
  refine ⟨low,?_⟩
  intro q mq
  obtain ⟨x,mx,a,ha,eq⟩ := onto _ _ mq
  obtain ⟨y,my,e⟩ := matchK _ mx
  obtain ⟨b,hb,ab⟩ := O.allMatch e ha
  subst q
  exact ⟨_,(liftK _ _ my).2 _ hb,O.L.carryMono hρ low ab⟩

#print axioms absorption
#print axioms images

/-- A first step going down never reaches a term matching an earlier,
larger parent through an allowed gap path. -/
theorem downCase {s x q z} (sx : ¬ O.V s x)
    (down : ¬ O.V x q) (via : O.problem.Via x q z) : ¬ O.E s z := by
  intro e
  have xz := O.L.trans ((O.L.total _ _).resolve_left sx) e.1
  rcases via.2 with eq|⟨cut,_⟩
  · subst z; exact down xz
  exact down (cut.elim id (O.L.trans xz))

/-- In the rising case, restore just the earlier selected point through
the putative match. Its two lower bounds lead to the range contradiction. -/
theorem upCase (links : O.Links) (range : O.RangeBound) {s p x q z}
    (sp : O.step s p) (sx : ¬ O.V s x) (pq : ¬ O.V p q)
    (up : O.V s p) (up' : O.V x q)
    (via : O.problem.Via x q z) : ¬ O.E s z := by
  intro e
  obtain ⟨ρ,good,l⟩ := links _ _ sp
  have mark := l (O.token p) (Or.inl rfl)
  obtain ⟨b,mb,t,d⟩ := e.2 _ mark
  have xs : O.V x s := (O.L.total _ _).resolve_left sx
  have tb : O.L.le (O.value x) b.1 :=
    O.L.trans (O.L.below xs (O.L.trans (O.L.trans xs up) (good.up _))) t
  have db : O.L.le (O.value p) b.2 := O.L.trans (good.up _) d
  have xz : O.V x z := O.L.trans xs e.1
  have lifted : ∃ a, a ∈ O.points q ∧ O.L.le (O.value x) a.1 ∧
      O.L.le (O.value p) a.2 := by
    rcases via.2 with eq|⟨_,path⟩
    · subst z; exact ⟨b,mb,tb,db⟩
    have path' : Path O.step (fun w => O.V x w) q z :=
      Path.map path (fun _ h => h.elim id (O.L.trans xz))
    exact O.liftAlong links path' up' mb tb db
  obtain ⟨a,m,lo,hi⟩ := lifted
  have step : O.step x q := via.1
  have qp : O.V q p := (O.L.total _ _).resolve_left pq
  exact range _ _ step (O.ne step up') _ m lo (O.L.trans qp hi)

theorem choiceOfStep (bounded : O.Bounded) (links : O.Links)
    (range : O.RangeBound) (recov : O.Recovery) : O.problem.ChoiceOfStep := by
  classical
  intro f desc
  have fail : ∃ g, (∀ j, O.InImages f (g j)) ∧ Seq.Thin O.V g := by
    apply Classical.byContradiction
    intro no
    exact recov f (fun g h b => no ⟨g,h,b⟩) desc
  obtain ⟨g,mem,down⟩ := fail
  let id0 := fun j => (mem j).choose
  have step (j) : O.step (f (id0 j)) (g j) := (mem j).choose_spec
  let S := O.problem.system (O.absorption links)
  let src := fun i => O.problem.Reach (f i)
  have old : S.Origins src := by
    refine ⟨?_,fun i => O.boundedSmall bounded (f i)⟩
    intro i x y r gap
    have a : Path O.step (fun _ => True) x y := Path.map gap (fun _ _ => trivial)
    right
    rcases r with eq|r
    · rw [eq]; exact a
    exact r.append trivial a
  have bad : S.Bad g := fun i j l e => down i j l e.1
  obtain ⟨a,inc,inc'⟩ := S.incOrigins old g bad id0 (fun j => Or.inr (Path.one (step j)))
  obtain ⟨b,ib,all⟩ := Seq.split (fun i => O.V (f (id0 (a i))) (g (a i)))
  refine ⟨fun i => id0 (a (b i)),fun i => g (a (b i)),fun i j l => inc' _ _ (ib i j l),
    fun i j l => down _ _ (inc _ _ (ib i j l)),fun _ => step _,?_⟩
  intro i j z l via
  have sx := desc _ _ (inc' _ _ (ib i j l))
  rcases all with pos|neg
  · exact O.upCase links range (step _) sx (down _ _ (inc _ _ (ib i j l))) (pos i) (pos j) via
  exact O.downCase sx (neg j) via

theorem matched (bounded : O.Bounded) (links : O.Links) (range : O.RangeBound)
    (covers : O.Covers) (recov : O.Recovery) (f : Nat → X) : ¬ Seq.Thin O.E f :=
  O.problem.selectiveGap (O.boundedSmall bounded) (O.absorption links)
    (O.images covers recov) (O.choiceOfStep bounded links range recov) f

theorem sameLabel (bounded : O.Bounded) (links : O.Links) (range : O.RangeBound)
    (covers : O.Covers) (recov : O.Recovery) (f : Nat → X) : ¬ Seq.Thin O.V f :=
  fun bad => O.matched bounded links range covers recov f (fun i j l e => bad i j l e.1)

#print axioms matched
#print axioms sameLabel

end Observations
end IHMS2
