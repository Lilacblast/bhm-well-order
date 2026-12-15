import IHMS2.ReturnSign

namespace IHMS2.Marked
open Copies Spine Field Letter Link

variable {E : Layout} {R : Rows} {T U : Sheet} {x y z r s h i j v k w t n m a b p : Nat}
  {A B : Nat → Prop}

/-- The segment is enumerated by physical addresses, endpoints included. -/
def segment (R : Rows) (k x y v : Nat) := v ∈ path R k y ∧ x ≤ v

def Closed (R : Rows) (k : Nat) (A : Nat → Prop) :=
  ∀ ⦃x y v⦄, A x → A y → segment R k x y v → A v

def Edge (R : Rows) (k x y : Nat) :=
  x ∈ path R k y ∧ x < y ∧ ∀ v, segment R k x y v → v < y → v = x

/-- BHM tests the whole continuation at every co-level return. -/
structure Return (T : Sheet) (k x y : Nat) : Prop where
  level : SameLevel (keys T) k x y

def NextAt (T : Sheet) (k x y : Nat) :=
  Return T k x y ∧ x < y ∧ ∀ v, segment (keys T) k x y v → x < v → v < y → ¬ Return T k x v

def coneLess (E : Layout) (T : Sheet) (k x y : Nat) :=
  Lex ((view E T).cone k x) ((view E T).cone k y)

structure Law (E : Layout) (T : Sheet) (k : Nat) (A : Nat → Prop) : Prop where
  rise : ∀ ⦃x y⦄, A x → A y → Edge (keys T) k x y → keys T k y ≤ keys T k x + 1
  range : ∀ ⦃x v y⦄, A x → A v → A y → NextAt T k x v → Return T k v y → v < y →
    (∀ z, segment (keys T) k v y z → z < y → Return T k x z → ¬ coneLess E T k z x) →
    coneLess E T k y v

theorem Law.small (u : Law E T k A) (f : ∀ x, B x → A x) : Law E T k B :=
  ⟨fun _ _ a b => u.rise (f _ a) (f _ b),
   fun _ _ _ a b c => u.range (f _ a) (f _ b) (f _ c)⟩

theorem closedSupport (E : Layout) (T : Sheet) (k r) :
    Closed (keys T) k (support E T (k+1) r) := by
  intro x y v a b c
  exact ⟨b.1,retainedAlong b.2.1 c.1 (Nat.le_trans (pathLimit a.2.1) c.2),
    Nat.lt_of_le_of_lt (pathLimit c.1) b.2.2⟩

/-- Only co-level returns require signs. Rank changes use one offset. -/
structure Carry (E : Layout) (T U : Sheet) (k : Nat) (A : Nat → Prop) : Prop where
  inside : Closed (keys T) k A
  segmentEq : ∀ ⦃x y⦄, A x → A y → ∀ v,
    segment (keys U) k x y v ↔ segment (keys T) k x y v
  height : ∃ d, ∀ x, A x → keys U k x + d = keys T k x
  tails : ∀ ⦃x y⦄, A x → A y → SameLevel (keys T) k x y →
    (TailSame U k x y ↔ TailSame T k x y) ∧ (TailFalls U k x y ↔ TailFalls T k x y)
  signs : ∀ ⦃x y⦄, A x → A y → SameLevel (keys T) k x y → Same (view E T) (view E U) k x y

namespace Carry

variable (c : Carry E T U k A)
include c

theorem arc (a : A x) (b : A y) :
    x ∈ path (keys U) k y ↔ x ∈ path (keys T) k y := by
  simpa [segment] using c.segmentEq a b x

theorem step (a : A x) (b : A y) : Edge (keys U) k x y ↔ Edge (keys T) k x y := by
  unfold Edge; simp only [c.arc a b,c.segmentEq a b]

theorem same (a : A x) (b : A y) :
    SameLevel (keys U) k x y ↔ SameLevel (keys T) k x y := by
  obtain ⟨d,q⟩ := c.height
  have e := q _ a
  have f := q _ b
  unfold SameLevel;rw [c.arc a b]
  constructor
  · rintro ⟨g,l,u⟩
    refine ⟨g,by omega,?_⟩
    intro v m r
    have y := (c.segmentEq a b v).mpr ⟨m,r⟩
    have p := q v (c.inside a b ⟨m,r⟩)
    have := u v y.1 r
    omega
  rintro ⟨g,l,u⟩
  refine ⟨g,by omega,?_⟩
  intro v m r
  have y := (c.segmentEq a b v).mp ⟨m,r⟩
  have p := q v (c.inside a b y)
  have := u v y.1 r
  omega

theorem returns (a : A x) (b : A y) : Return U k x y ↔ Return T k x y := by
  exact ⟨fun g => ⟨(c.same a b).mp g.1⟩,fun g => ⟨(c.same a b).mpr g.1⟩⟩

theorem first (a : A x) (b : A y) : NextAt U k x y ↔ NextAt T k x y := by
  unfold NextAt
  simp only [c.returns a b,c.segmentEq a b]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact forall_congr' fun _ => forall_congr' (fun z =>
    by rw [c.returns a (c.inside a b z)])

#print axioms first

theorem transmit (old : Law E T k A) : Law E U k A := by
  obtain ⟨d,q⟩ := c.height
  constructor
  · intro x y a b e
    have := old.rise a b ((c.step a b).mp e)
    have f := q x a;have g := q y b
    omega
  intro x v y a b t e m l all
  have u := (c.returns b t).mp m
  apply (c.signs b t u.1).2.mp
  apply old.range a b t ((c.first a b).mp e) u l
  intro z s lt r
  have field := c.inside b t s
  exact mt (c.signs a field r.1).2.mp
    (all z ((c.segmentEq b t z).mpr s) lt ((c.returns a field).mpr r))

end Carry

theorem moveCarry (orig : plain T) (b : stocked T s) (q : blank T E.m)
    (l : k ≤ h) (hi : h < E.m) :
    Carry E T (move T h r s) k (support E T (k+1) r) := by
  refine ⟨closedSupport _ _ _ _,fun _ _ _ _ v => ?_,⟨_,fun _ a => (shiftAmount a l).1⟩,?_,?_⟩
  · simp only [segment,moveKept l]
  · intro x y a f u
    obtain ⟨v,w⟩ := shiftAmount (s:=s) a l
    obtain ⟨v',w'⟩ := shiftAmount (s:=s) f l
    have e := u.2.1
    exact tailByExact (returnExact orig b l a f u) (pairedNum w w' (by omega))
      (pairedNum (a.next.1 _ (by omega)) (f.next.1 _ (by omega)) e)
  intro x y a f u
  exact ExactSame (by omega) (by omega) q (q.moveBlank hi) (returnExact orig b l a f u)

theorem moveLaw (orig : plain T) (b : stocked T s) (q : blank T E.m)
    (l : k ≤ h) (hi : h < E.m) (p : regular T (h+1) r)
    (u : Law E T k (support E T (k+1) r)) :
    Law E (move T h r s) k (support E (move T h r s) (k+1) r) := by
  rw [supportKept p l]
  exact (moveCarry orig b q l hi).transmit u

#print axioms moveLaw

theorem rootClosed (E : Layout) (T : Sheet) (k r) :
    Closed (keys T) k (support E T k r) := by
  intro x y v a b c
  exact ⟨b.1,comparable b.2.1 c.1 (Nat.le_trans (pathLimit a.2.1) c.2),
    Nat.lt_of_le_of_lt (pathLimit c.1) b.2.2⟩

theorem relLevel (d : Rel E.m k s (tree E T) (tree E U) r)
    (l : k ≤ E.m) (a : support E T k r x) :
    AtLevel E.m k s (view E T) (view E U) k x := by
  have e := d.tests empty (noneAllowed _ _) x (onTree.mpr a) k (Nat.le_refl _) l
  simpa only [tree,zeroMask] using e

theorem relEqual (d : Rel E.m k s (tree E T) (tree E U) r)
    (a : support E T k r x) (j) (l : k ≤ j) : U j x = T j x := by
  have e := (d.coords empty (noneAllowed _ _) x (onTree.mpr a)).2 j l
  simpa only [tree,zeroMask,view] using e.symm

theorem relCarry (d : Rel E.m k s (tree E T) (tree E U) r) (l : k ≤ E.m) :
    Carry E T U k (support E T k r) := by
  have root := onTree.mp d.root
  have e : support E T k r = support E U k r := (relLevel d l root).supp
  refine ⟨rootClosed _ _ _ _,?_,⟨0,?_⟩,?_,?_⟩
  · intro x y a b v
    constructor
    · rintro ⟨g,u⟩
      have atU : support E U k r v := rootClosed E U k r (e ▸ a) (e ▸ b) ⟨g,u⟩
      have atT : support E T k r v := e ▸ atU
      have eq : support E T k v = support E U k v := (relLevel d l atT).supp
      have w : support E U k v y := ⟨atU.next.1,g,b.2.2⟩
      rw [← eq] at w
      exact ⟨w.2.1,u⟩
    rintro ⟨g,u⟩
    have atT := rootClosed E T k r a b ⟨g,u⟩
    have eq : support E T k v = support E U k v := (relLevel d l atT).supp
    have w : support E T k v y := ⟨atT.next.1,g,b.2.2⟩
    rw [eq] at w
    exact ⟨w.2.1,u⟩
  · intro x a
    exact congrArg key (relEqual d a k (Nat.le_refl _))
  · intro x y a b _
    have u : TailSame U k x y ↔ TailSame T k x y := by
      unfold TailSame
      exact forall_congr' fun j => forall_congr' fun q =>
        by rw [relEqual d a _ (Nat.le_of_lt q),relEqual d b _ (Nat.le_of_lt q)]
    refine ⟨u,?_⟩
    unfold TailFalls
    apply forall_congr';intro j;apply forall_congr';intro q
    rw [relEqual d a j (Nat.le_of_lt q),relEqual d b j (Nat.le_of_lt q)]
    have prev : (∀ v, k < v → v < j → U v x = U v y) ↔
        ∀ v, k < v → v < j → T v x = T v y :=
      forall_congr' fun v => forall_congr' fun m => by
        rw [relEqual d a v (Nat.le_of_lt m),relEqual d b v (Nat.le_of_lt m)]
    rw [prev]
  intro x y a b m
  exact (relLevel d l a).sign y ⟨a.next.1,m.1,b.2.2⟩

#print axioms relCarry

end IHMS2.Marked
