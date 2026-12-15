import IHMS2.FieldTransport

/- Same-level composition, restriction, and promotion of projection data.
Physical addresses are kept when re-rooting. A mask restores individual
fields. No blanket erasure of a subtree is allowed. -/
namespace IHMS2.Link

open Field Letter

variable {P : Type}

abbrev Mask (P : Type) := P → Nat → Prop

def empty : Mask P := fun _ _ => False

def join (a b : Mask P) : Mask P := fun x i => a x i ∨ b x i

theorem emptyRight (a : Mask P) : join a empty = a := by
  funext x i
  exact or_false _

theorem joinAssoc (a b c : Mask P) : join (join a b) c = join a (join b c) := by
  funext x i
  exact propext or_assoc

/-- All cones and supports for one fixed row count. A support at k
means D_(k-1), empty if F_k is undefined. -/
structure View (P : Type) where
  field : P → Nat → Letter
  sup : Nat → P → P → Prop
  cone : Nat → P → List Letter

abbrev Tree (P : Type) := Mask P → View P

def untag (T : Tree P) (a : Mask P) : Tree P := fun b => T (join a b)

theorem untagEmpty (T : Tree P) (a : Mask P) : untag T a empty = T a := by
  simp [untag,emptyRight]

def On (T : Tree P) (u : P) (h : Nat) : P → Prop := (T empty).sup h u

def Allows (A : P → Prop) (h : Nat) (a : Mask P) :=
  ∀ ⦃x i⦄, a x i → A x ∧ h ≤ i

theorem Allows.weaken {A B : P → Prop} {a : Mask P} {h k}
    (ok : Allows A k a) (sub : ∀ x, A x → B x) (le : h ≤ k) :
    Allows B h a := fun x _ e => ⟨sub x (ok e).1,Nat.le_trans le (ok e).2⟩

theorem Allows.both {A : P → Prop} {a b : Mask P} {h}
    (l : Allows A h a) (r : Allows A h b) :
    Allows A h (join a b) := fun _ _ e => Or.elim e (fun m => l m) (fun m => r m)

theorem noneAllowed (A : P → Prop) (h) : Allows A h empty := by
  intro x i e
  contradiction

/-- Only intrinsic properties of support sets are used. -/
structure Nested (T : Tree P) : Prop where
  below : ∀ {u v w h}, On T u h v → On T v h w → On T u h w
  lower : ∀ {u x h}, On T u (h+1) x → On T u h x
  fixed : ∀ {u h a}, Allows (On T u h) h a → (T a).sup h = (T empty).sup h

def schedule (width h α : Nat) : Schedule :=
  fun i => if i % width < h then some α else none

def cut (width h α : Nat) := clip (schedule width h α) 0

def short (T : View P) (k : Nat) (x : P) := clip base 0 (T.cone k x)

theorem moreRows {m i h α β : Nat} (le : i ≤ h) (ab : α ≤ β) (j a) :
    hit (schedule m i β j) a = true → hit (schedule m h α j) a = true := by
  cases a <;> simp only [schedule] <;> (repeat' split) <;> simp [hit] <;> omega

theorem absorb {m h i α β : Nat} (le : i ≤ h) (ab : α ≤ β) (l) :
    cut m h α (cut m i β l) = cut m h α l := by
  apply clipClip
  intro j a
  cases e : hit (schedule m i β j) a
  · simp
  simp [moreRows le ab j a e]

theorem stillOld {α : Nat} {l : List Letter} (prev : ∀ x ∈ l, old α x)
    (m h i : Nat) :
    clip (schedule m h α) i l = clip base i l := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have o := prev _ List.mem_cons_self
    have e : hit (schedule m h α i) x = hit (base i) x := by
      cases x <;> simp only [schedule,base] <;> split <;> simp [old,hit] at * <;> omega
    rw [clip,clip,e,ih (fun y m => prev y (List.mem_cons_of_mem _ m))]

theorem shortOld {α} {V : View P} {x k} (m h)
    (prev : ∀ a ∈ V.cone k x, old α a) :
    cut m h α (short V k x) = short V k x := by
  unfold cut short
  rw [stillOld (l:=clip base 0 (V.cone k x))]
  · exact clippedWord _ _
  generalize V.cone k x = l at *
  suffices ∀ i a, a ∈ clip base i l → old α a from this 0
  induction l with
  | nil => simp [clip]
  | cons x xs ih =>
    intro i a p
    rw [clip] at p
    split at p
    · simp only [List.mem_singleton] at p
      subst a; trivial
    rcases List.mem_cons.mp p with e|p
    · exact prev a (List.mem_cons.mpr (Or.inl e))
    exact ih (fun y t => prev y (List.mem_cons_of_mem _ t)) (i+1) a p

#print axioms shortOld

/-- At one active position x, each lower input coordinate is the sum
of the input base and the output coordinate. -/
def Coord (h : Nat) (S T : View P) (u x : P) :=
  (∀ j, j < h → ∃ a b, S.field u j = num a ∧ S.field x j = num (a+b) ∧
    T.field x j = num b) ∧
  (∀ j, h ≤ j → S.field x j = T.field x j)

theorem coordSub {S T U : View P} {h : Nat} {u v x}
    (v0 : Coord h S T u v) (x0 : Coord h S T u x) (x1 : Coord h T U v x) :
    Coord h S U v x := by
  constructor
  · intro j l
    obtain ⟨a,b,e,f,g⟩ := v0.1 j l
    obtain ⟨a',c,e',f',g'⟩ := x0.1 j l
    obtain ⟨b',d,i,p,q⟩ := x1.1 j l
    have aa := num.inj (e'.symm.trans e)
    have bb := num.inj (i.symm.trans g)
    have cc := num.inj (g'.symm.trans p)
    exact ⟨a+b,d,f,by rw [f',aa,cc,bb,Nat.add_assoc],q⟩
  exact fun j l => (x0.2 j l).trans (x1.2 j l)

def Same (S T : View P) (k : Nat) (x y : P) :=
  (Lex (S.cone k x) (S.cone k y) ↔ Lex (T.cone k x) (T.cone k y)) ∧
  (Lex (S.cone k y) (S.cone k x) ↔ Lex (T.cone k y) (T.cone k x))

theorem Same.trans {S T U : View P} {k x y} (l : Same S T k x y)
    (r : Same T U k x y) : Same S U k x y :=
  ⟨l.1.trans r.1,l.2.trans r.2⟩

structure AtLevel (m h α : Nat) (S T : View P) (k : Nat) (x : P) : Prop where
  supp : S.sup k x = T.sup k x
  restore : S.sup k x x → cut m h α (short T k x) = short S k x
  sign : ∀ y, S.sup k x y → Same S T k x y

theorem AtLevel.comp {m h α β} {S T U : View P} {k x}
    (a : AtLevel m h α S T k x) (b : AtLevel m h β T U k x)
    (le : α ≤ β) : AtLevel m h α S U k x := by
  refine ⟨a.supp.trans b.supp,?_,?_⟩
  · intro active
    rw [← absorb (Nat.le_refl h) le,b.restore (a.supp ▸ active),a.restore active]
  intro y l
  exact (a.sign _ l).trans (b.sign _ (a.supp ▸ l))

/-- Test data of a projection. Tree shape, minimum allowed future
rank, and admissibility of the result are checked separately. -/
structure Rel (m h α : Nat) (S T : Tree P) (u : P) : Prop where
  root : On S u h u
  coords : ∀ a, Allows (On S u h) h a →
    ∀ x, On S u h x → Coord h (S a) (T a) u x
  tests : ∀ a, Allows (On S u h) h a →
    ∀ x, On S u h x → ∀ k, h ≤ k → k ≤ m → AtLevel m h α (S a) (T a) k x

variable {m h α β : Nat} {S T U : Tree P} {u v x : P}

theorem Rel.onEq (a : Rel m h α S T u) (l : h ≤ m) :
    On S u h = On T u h :=
  (a.tests empty (noneAllowed _ _) u a.root h (Nat.le_refl _) l).supp

theorem Rel.sub (a : Rel m h α S T u) (l : h ≤ m) (v0 : On S u h v) :
    On S v h = On T v h :=
  (a.tests empty (noneAllowed _ _) v v0 h (Nat.le_refl _) l).supp

theorem Rel.comp (a : Rel m h α S T u) (b : Rel m h β T U v)
    (ns : Nested S) (l : h ≤ m) (v0 : On S u h v) (le : α ≤ β) :
    Rel m h α S U v := by
  have same := a.sub l v0
  have sub : ∀ x, On S v h x → On S u h x := fun _ p => ns.below v0 p
  refine ⟨same ▸ b.root,?_,?_⟩
  · intro mask ok x p
    have e := a.coords mask (ok.weaken sub (Nat.le_refl _))
    exact coordSub (e _ v0) (e _ (sub x p)) (b.coords mask (same ▸ ok) x (same ▸ p))
  intro mask ok x p k low high
  exact (a.tests _ (ok.weaken sub (Nat.le_refl _)) _ (sub x p) _ low high).comp
    (b.tests _ (same ▸ ok) _ (same ▸ p) _ low high) le

#print axioms Rel.comp

theorem untagOn {a : Mask P} (n : Nested S) (ok : Allows (On S u h) h a)
    (z : P) : On (untag S a) z h = On S z h := by
  unfold On
  rw [untagEmpty,n.fixed ok]

theorem Rel.unmask (r : Rel m h α S T u) (n : Nested S)
    {a : Mask P} (ok : Allows (On S u h) h a) :
    Rel m h α (untag S a) (untag T a) u := by
  have e := untagOn n ok u
  refine ⟨e ▸ r.root,?_,?_⟩
  · intro b t x p
    exact r.coords (join a b) (ok.both (e ▸ t)) _ (e ▸ p)
  intro b t x p
  exact r.tests (join a b) (ok.both (e ▸ t)) _ (e ▸ p)

def spot (x : P) (h : Nat) : Mask P := fun y i => x = y ∧ h = i

theorem spotOk (p : On S u h v) : Allows (On S u h) h (spot v h) := by
  intro y i eq
  rcases eq with ⟨rfl,rfl⟩
  exact ⟨p,Nat.le_refl _⟩

theorem Rel.viaExit (a : Rel m h α S T u) (p : On S u h v)
    (b : Rel m h β (untag T (spot v h)) U v)
    (ns : Nested S) (ne : Nested (untag S (spot v h))) (l : h ≤ m) (le : α ≤ β) :
    Rel m h α (untag S (spot v h)) U v := by
  have e := untagOn ns (spotOk p) u
  exact (a.unmask ns (spotOk p)).comp b ne l (e ▸ p) le

/-- A local equality of clipped words and signs is sufficient at an
old exit. Outside the old support the physical columns may have changed. -/
structure Unchanged (m h : Nat) (S T : Tree P) (w : P) : Prop where
  zone : On S w h = On T w h
  fields : ∀ a, Allows (On S w h) h a → ∀ x, On S w h x →
    (S a).field x = (T a).field x
  supports : ∀ a, Allows (On S w h) h a → ∀ x, On S w h x →
    ∀ k, h ≤ k → k ≤ m → (S a).sup k x = (T a).sup k x
  words : ∀ a, Allows (On S w h) h a → ∀ x, On S w h x →
    ∀ k, h ≤ k → k ≤ m → (S a).sup k x x → short (S a) k x = short (T a) k x
  signs : ∀ a, Allows (On S w h) h a → ∀ x, On S w h x →
    ∀ k, h ≤ k → k ≤ m → ∀ y, (S a).sup k x y → Same (S a) (T a) k x y

theorem Unchanged.pull (e : Unchanged m h S T v) (b : Rel m h β T U v) :
    Rel m h β S U v := by
  have root : On S v h v := e.zone ▸ b.root
  refine ⟨root,?_,?_⟩
  · intro a ok x act
    have c := b.coords a (e.zone ▸ ok) x (e.zone ▸ act)
    unfold Coord
    rw [e.fields a ok v root,e.fields a ok x act]
    exact c
  intro a ok x act k lo hi
  have q := b.tests a (e.zone ▸ ok) x (e.zone ▸ act) k lo hi
  have s := e.supports a ok x act k lo hi
  exact ⟨s.trans q.supp,fun dx =>
      (q.restore (s ▸ dx)).trans (e.words a ok x act k lo hi dx).symm,
    fun y dy => (e.signs a ok x act k lo hi y dy).trans (q.sign y (s ▸ dy))⟩

#print axioms Rel.viaExit
#print axioms Unchanged.pull

theorem coordRaise {S T U : View P} {h : Nat} {u x}
    (z : Coord h S T u u) (a : Coord h S T u x) (b : Coord (h+1) T U u x) :
    Coord (h+1) S U u x := by
  constructor
  · intro j l
    obtain ⟨d,e,p,q,r⟩ := b.1 j l
    by_cases jh : j < h
    · obtain ⟨f,g,i,t,k⟩ := a.1 j jh
      obtain ⟨o,c,y,w,s⟩ := z.1 j jh
      have dg := num.inj (k.symm.trans q)
      have zz := num.inj (y.symm.trans w)
      have dc := num.inj (p.symm.trans s)
      have ge : g = e := by omega
      exact ⟨f,e,i,by rw [t,ge],r⟩
    exact ⟨d,e,(z.2 _ (Nat.le_of_not_gt jh)).trans p,
      (a.2 _ (Nat.le_of_not_gt jh)).trans q,r⟩
  exact fun j l => (a.2 j (by omega)).trans (b.2 j l)

theorem AtLevel.raise {S T U : View P} {k x}
    (a : AtLevel m h α S T k x) (b : AtLevel m (h+1) β T U k x)
    (le : α ≤ β) (prev : S.sup k x x → ∀ c ∈ S.cone k x, old α c) :
    AtLevel m (h+1) α S U k x := by
  refine ⟨a.supp.trans b.supp,?_,?_⟩
  · intro e
    have inc := moreRows (m:=m) (Nat.le_succ h) (Nat.le_refl α)
    have eq := extraRows inc (a.restore e) (shortOld m (h+1) (prev e))
    rw [← absorb (Nat.le_refl (h+1)) le,b.restore (a.supp ▸ e)]
    exact eq
  intro y e
  exact (a.sign y e).trans (b.sign y (a.supp ▸ e))

/-- A restored payload is a number. New formal exits contribute no
real stamp. Thus the old ranks in a cone are bounded by the source. -/
def Fresh (m h α : Nat) (S : Tree P) (u : P) :=
  ∀ a, Allows (On S u h) h a → ∀ x, On S u h x →
    ∀ k, h ≤ k → k ≤ m → (S a).sup k x x → ∀ c ∈ (S a).cone k x, old α c

theorem Rel.raise (a : Rel m h α S T u) (b : Rel m (h+1) β T U u)
    (ns : Nested S) (l : h+1 ≤ m) (le : α ≤ β) (oldS : Fresh m h α S u) :
    Rel m (h+1) α S U u := by
  have same : On S u (h+1) = On T u (h+1) :=
    (a.tests empty (noneAllowed _ _) u a.root _ (Nat.le_succ _) l).supp
  have sub : ∀ x, On S u (h+1) x → On S u h x := fun _ t => ns.lower t
  refine ⟨same ▸ b.root,?_,?_⟩
  · intro mask ok x p
    have c := a.coords mask (ok.weaken sub (Nat.le_succ h))
    exact coordRaise (c _ a.root) (c _ (sub x p)) (b.coords mask (same ▸ ok) x (same ▸ p))
  intro mask ok x p k low high
  have ok' := ok.weaken sub (Nat.le_succ h)
  have low' := Nat.le_trans (Nat.le_succ _) low
  exact (a.tests _ ok' _ (sub x p) k low' high).raise
    (b.tests mask (same ▸ ok) _ (same ▸ p) _ low high) le
    (oldS mask ok' _ (sub x p) k low' high)

#print axioms Rel.raise

/-- External data of an instance. The minimum source rank includes
the floor and the bound on every real tag of the input. The ordered
shape includes the physical addresses of all nodes of a subtree. -/
structure Context (P : Type) where
  tree : Tree P
  shape : P → List P
  floor : Nat

def Fits (m h α : Nat) (A B : Context P) (u : P) :=
  A.floor ≤ α ∧ α ≤ B.floor ∧
  (∀ x, On A.tree u h x → A.shape x = B.shape x) ∧
  Rel m h α A.tree B.tree u

def Image (m h : Nat) (good : Context P → P → Prop) (A : Context P) (u : P)
    (B : Context P) :=
  good B u ∧ ∃ α, Fits m h α A B u

variable {A B C : Context P}

theorem Fits.comp (a : Fits m h α A B u) (b : Fits m h β B C v)
    (ns : Nested A.tree) (l : h ≤ m) (v0 : On A.tree u h v) :
    Fits m h α A C v := by
  have le := Nat.le_trans a.2.1 b.1
  have same := a.2.2.2.sub l v0
  exact ⟨a.1,Nat.le_trans le b.2.1,fun x e =>
    (a.2.2.1 x (ns.below v0 e)).trans (b.2.2.1 x (same ▸ e)),
    a.2.2.2.comp b.2.2.2 ns l v0 le⟩

theorem Fits.raise (a : Fits m h α A B u) (b : Fits m (h+1) β B C u)
    (ns : Nested A.tree) (l : h+1 ≤ m) (oldA : Fresh m h α A.tree u) :
    Fits m (h+1) α A C u := by
  have le := Nat.le_trans a.2.1 b.1
  have r := a.2.2.2
  have same : On A.tree u (h+1) = On B.tree u (h+1) :=
    (r.tests empty (noneAllowed _ _) u r.root _ (Nat.le_succ _) l).supp
  exact ⟨a.1,Nat.le_trans le b.2.1,fun x e =>
    (a.2.2.1 x (ns.lower e)).trans (b.2.2.1 x (same ▸ e)),
    r.raise b.2.2.2 ns l le oldA⟩

def remove (A : Context P) (v : P) (h : Nat) : Context P :=
  { A with tree := untag A.tree (spot v h) }

theorem Fits.removeBoth (a : Fits m h α A B u) (p : On A.tree u h v)
    (ns : Nested A.tree) :
    Fits m h α (remove A v h) (remove B v h) u := by
  have same := untagOn ns (spotOk p) u
  exact ⟨a.1,a.2.1,fun x e => a.2.2.1 x (same ▸ e),a.2.2.2.unmask ns (spotOk p)⟩

theorem Image.viaExit {good : Context P → P → Prop} (a : Fits m h α A B u)
    (p : On A.tree u h v) (b : Image m h good (remove B v h) v C)
    (ns : Nested A.tree) (ne : Nested (remove A v h).tree) (l : h ≤ m) :
    Image m h good (remove A v h) v C := by
  obtain ⟨c,β,e⟩ := b
  have v' : On (remove A v h).tree u h v := by
    unfold remove
    exact untagOn ns (spotOk p) u ▸ p
  exact ⟨c,α,(a.removeBoth p ns).comp e ne l v'⟩

theorem Image.pull {good : Context P → P → Prop}
    (d : A.floor ≤ B.floor) (shape : ∀ x, On A.tree v h x → A.shape x = B.shape x)
    (e : Unchanged m h A.tree B.tree v) (b : Image m h good B v C) :
    Image m h good A v C := by
  obtain ⟨c,β,q⟩ := b
  exact ⟨c,β,Nat.le_trans d q.1,q.2.1,fun x p =>
    (shape x p).trans (q.2.2.1 x (e.zone ▸ p)),e.pull q.2.2.2⟩

#print axioms Fits.comp
#print axioms Fits.raise
#print axioms Image.viaExit
#print axioms Image.pull

end IHMS2.Link
