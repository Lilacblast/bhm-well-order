import BHM.WorldLift
import IHMS2.ConePaths

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {T : Canvas} {x y z w h i k j : Nat} {a b : Rank}

/-- Same active height without a dip. Upper cells stay in the comparison. -/
structure Twin (T : Canvas) (h x y : Nat) : Prop where
  level : SameLevel (cols T) h x y

def Point (h : Nat) (P : Site) (y : Nat) := P.r < y ∧ P.on h y ∧ Twin P.T h P.r y
def Prior (h : Nat) (P : Site) (y x : Nat) :=
  Point h P x ∧ x < y ∧ x ∈ path (cols P.T) h y

open Classical in
noncomputable def pts (h : Nat) (P : Site) :=
  (List.range P.E.n).filter fun y => decide (Point h P y)

open Classical in
noncomputable def prev (h : Nat) (P : Site) (y : Nat) :=
  (List.range y).filter fun x => decide (Prior h P y x)

def Entry (h : Nat) (P : Site) (x : Nat) := Point h P x ∧ prev h P x = []

theorem inPts : x ∈ pts h P ↔ Point h P x := by
  simp [pts]; exact fun m => m.2.1.2.2

theorem inPrev : x ∈ prev h P y ↔ Prior h P y x := by
  simp [prev]; exact fun m => m.2.1

theorem prevSorted (h P y) : (prev h P y).Pairwise (· < ·) := by
  exact List.pairwise_lt_range.filter _

theorem priorFirst {l} (e : prev h P y = x::l) : Entry h P x := by
  have g := inPrev.mp (show x ∈ prev h P y from e.symm ▸ List.mem_cons_self)
  refine ⟨g.1,List.eq_nil_iff_forall_not_mem.mpr ?_⟩
  intro v m
  have f := inPrev.mp m
  have d : v ∈ prev h P y :=
    inPrev.mpr ⟨f.1,Nat.lt_trans f.2.1 g.2.1,transit f.2.2 g.2.2⟩
  have k := prevSorted h P y
  rw [e] at k d
  rcases List.mem_cons.mp d with rfl|r
  · exact Nat.lt_irrefl _ f.2.1
  exact Nat.lt_asymm f.2.1 ((List.pairwise_cons.mp k).1 _ r)

theorem Twin.trans (p : Twin T h x y) (q : Twin T h y z) : Twin T h x z := by
  refine ⟨⟨transit p.1.1 q.1.1,p.1.2.1.trans q.1.2.1,?_⟩⟩
  intro v m l
  rcases Nat.le_total v y with d|d
  · exact p.1.2.2 v (comparable m q.1.1 d) l
  rw [p.1.2.1];exact q.1.2.2 _ m d

theorem Twin.part (p : Twin T h x y) (q : Twin T h x z)
    (l : y ∈ path (cols T) h z) : Twin T h y z := by
  refine ⟨⟨l,p.1.2.1.symm.trans q.1.2.1,?_⟩⟩
  intro v m d;rw [← p.1.2.1]
  exact q.1.2.2 _ m (Nat.le_trans (pathLimit p.1.1) d)

theorem Site.on.between (p : P.on h y) (m : x ∈ path (cols P.T) h y)
    (l : P.r ≤ x) : P.on h x :=
  ⟨p.1,comparable p.2.1 m l,Nat.lt_of_le_of_lt (pathLimit m) p.2.2⟩

theorem Project.chain (d : Project h a P Q) (hi : h ≤ P.E.m)
    (m : P.on h y) (l : P.r ≤ x) :
    x ∈ path (cols P.T) h y ↔ x ∈ path (cols Q.T) h y := by
  constructor
  · intro u
    have g := m.between u l
    exact ((d.sameAt hi g y).mp ⟨g.next.1,u,m.2.2⟩).2.1
  intro u
  have n := (d.same hi _).mp m
  have g := n.between u (d.root.symm ▸ l)
  exact ((d.sameAt hi ((d.same hi _).mpr g) y).mpr ⟨g.next.1,u,n.2.2⟩).2.1

theorem Project.key (d : Project h a P Q) (m : P.on h x) :
    cols P.T h x = cols Q.T h x := by
  unfold cols;rw [d.highField m (Nat.le_refl _)]

theorem Project.twin (d : Project h a P Q) (hi : h ≤ P.E.m)
    (m : P.on h y) : Twin P.T h P.r y ↔ Twin Q.T h Q.r y := by
  rw [d.root]
  have n := (d.same hi _).mp m
  have between : (∀ v ∈ path (cols P.T) h y, P.r ≤ v → cols P.T h P.r ≤ cols P.T h v) ↔
      (∀ v ∈ path (cols Q.T) h y, P.r ≤ v → cols Q.T h P.r ≤ cols Q.T h v) := by
    constructor
    · intro f v u l
      have p := (d.chain hi m l).mpr u
      rw [← d.key m.self,← d.key (m.between p l)];exact f _ p l
    intro f v u l
    rw [d.key m.self,d.key (m.between u l)];exact f _ ((d.chain hi m l).mp u) l
  have a : SameLevel (cols P.T) h P.r y ↔ SameLevel (cols Q.T) h P.r y := by
    unfold SameLevel
    rw [between,d.key m.self,d.key m,d.chain hi m (Nat.le_refl _)]
  exact ⟨fun p => ⟨a.mp p.1⟩, fun p => ⟨a.mpr p.1⟩⟩

theorem Project.point (d : Project h a P Q) (hi : h ≤ P.E.m) :
    Point h P y ↔ Point h Q y := by
  exact ⟨fun e => ⟨d.root.symm ▸ e.1,(d.same hi _).mp e.2.1,(d.twin hi e.2.1).mp e.2.2⟩,
    fun e => ⟨d.root ▸ e.1,(d.same hi _).mpr e.2.1,
      (d.twin hi ((d.same hi _).mpr e.2.1)).mpr e.2.2⟩⟩

#print axioms Project.point
#print axioms priorFirst

theorem sortedExt {v l : List Nat} (p : v.Pairwise (· < ·)) (q : l.Pairwise (· < ·))
    (m : ∀ x, x ∈ v ↔ x ∈ l) : v = l := by
  induction v generalizing l with
  | nil =>
    symm;apply List.eq_nil_iff_forall_not_mem.mpr;intro x e
    exact List.not_mem_nil ((m _).mpr e)
  | cons x v ih =>
    cases l with
    | nil => exact False.elim (List.not_mem_nil ((m x).mp List.mem_cons_self))
    | cons y l =>
      rw [List.pairwise_cons] at p q
      have smallest {a b : Nat} {t : List Nat} (d : ∀ u ∈ t, b < u) (e : a ∈ b::t) :
          b ≤ a := by
        rcases List.mem_cons.mp e with rfl|g
        · exact Nat.le_refl _
        exact Nat.le_of_lt (d _ g)
      have g := Nat.le_antisymm (smallest p.1 ((m y).mpr List.mem_cons_self))
        (smallest q.1 ((m x).mp List.mem_cons_self))
      subst y;apply congrArg (List.cons x);apply ih p.2 q.2
      intro z;by_cases e : z = x
      · subst z
        exact iff_of_false (fun r => Nat.lt_irrefl _ (p.1 x r)) (fun r => Nat.lt_irrefl _ (q.1 x r))
      simpa [e] using m z

theorem Project.prior (d : Project h a P Q) (hi : h ≤ P.E.m) (m : P.on h y) :
    prev h P y = prev h Q y := by
  apply sortedExt (prevSorted ..) (prevSorted ..)
  intro x;rw [inPrev,inPrev]
  unfold Prior
  rw [← d.point hi]
  exact and_congr_right fun p => and_congr_right fun _ => d.chain hi m (Nat.le_of_lt p.1)

theorem Entry.inside (e : Entry h P x) (q : Point h (P.atPos x) y) :
    Point h P y := ⟨Nat.lt_trans e.1.1 q.1,e.1.2.1.down q.2.1,e.1.2.2.trans q.2.2⟩

theorem Entry.backward (e : Entry h P x) (q : Point h P y)
    (m : x ∈ prev h P y) : Point h (P.atPos x) y := by
  have f := inPrev.mp m
  exact ⟨f.2.1,⟨e.1.2.1.next.1,f.2.2,q.2.1.2.2⟩,e.1.2.2.part q.2.2 f.2.2⟩

theorem Entry.split (e : Entry h P x) (q : Point h (P.atPos x) y) :
    prev h P y = x :: prev h (P.atPos x) y := by
  apply sortedExt (prevSorted ..)
  · exact List.pairwise_cons.mpr ⟨fun _ u => (inPrev.mp u).1.1,prevSorted ..⟩
  intro z
  rw [inPrev,List.mem_cons,inPrev]
  constructor
  · intro g
    rcases Nat.lt_trichotomy z x with l|l|l
    · have no : z ∈ prev h P x := inPrev.mpr
        ⟨g.1,l,comparable g.2.2 q.2.1.2.1 (Nat.le_of_lt l)⟩
      rw [e.2] at no;contradiction
    · exact .inl l
    have on := comparable q.2.1.2.1 g.2.2 (Nat.le_of_lt l)
    exact .inr ⟨e.backward g.1 (inPrev.mpr ⟨e.1,l,on⟩),g.2⟩
  rintro (rfl|g)
  · exact ⟨e.1,q.1,q.2.1.2.1⟩
  exact ⟨e.inside g.1,g.2⟩

#print axioms Project.prior
#print axioms Entry.split
end IHMS2.Real
