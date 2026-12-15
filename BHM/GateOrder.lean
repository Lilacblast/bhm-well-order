import BHM.TraceOrder

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

/-- Column first, then row. -/
def BeforeCell (i j x y : Nat) := i < x ∨ (i = x ∧ j < y)

theorem EarlierCode.cell (e : EarlierCode A B x y) (l : BeforeCell i j x y) : A j i = B j i := by
  rcases l with l|⟨rfl,l⟩
  · exact e.1 i l j
  exact e.2 j l

theorem earlierOf (e : ∀ i j, BeforeCell i j x y → A j i = B j i) : EarlierCode A B x y :=
  ⟨fun i l j => e i j (.inl l), fun j l => e x j (.inr ⟨rfl,l⟩)⟩

theorem EarlierCode.rev (e : EarlierCode A B x y) : EarlierCode B A x y :=
  earlierOf fun _ _ l => (e.cell l).symm

theorem EarlierCode.join (e : EarlierCode A B x y) (f : EarlierCode B C x y) :
    EarlierCode A C x y := earlierOf fun _ _ l => (e.cell l).trans (f.cell l)

theorem EarlierCode.sub (e : EarlierCode A B x y) (l : BeforeCell i j x y) :
    EarlierCode A B i j := by
  apply earlierOf;intro a b t;apply e.cell
  unfold BeforeCell at *;omega

theorem Loses.tri (A B : Codes) : A = B ∨ Loses A B ∨ Loses B A := by
  by_cases ex : ∃ i, ∃ j, A j i ≠ B j i
  · obtain ⟨i,h,hmin⟩ := leastWitness ex
    obtain ⟨j,diff,jmin⟩ := leastWitness h
    have prev : EarlierCode A B i j := by
      constructor
      · intro a l b
        exact Classical.byContradiction fun t => Nat.not_le_of_gt l (hmin a ⟨b,t⟩)
      intro b l;exact Classical.byContradiction fun t => Nat.not_le_of_gt l (jmin b t)
    rcases Field.total (A j i) (B j i) with s|s|s
    · contradiction
    · exact .inr (.inl ⟨i,j,prev,s⟩)
    exact .inr (.inr ⟨i,j,prev.rev,s⟩)
  exact .inl (by funext j i;exact Classical.byContradiction fun h => ex ⟨i,j,h⟩)

theorem Loses.trans (e : Loses A B) (f : Loses B C) : Loses A C := by
  obtain ⟨i,j,g,l⟩ := e
  obtain ⟨x,y,h,m⟩ := f
  by_cases a : BeforeCell i j x y
  · exact ⟨i,j,g.join (h.sub a),by rwa [← h.cell a]⟩
  by_cases b : BeforeCell x y i j
  · exact ⟨x,y,(g.sub b).join h,by rwa [g.cell b]⟩
  unfold BeforeCell at a b
  obtain rfl : x = i := by omega
  obtain rfl : y = j := by omega
  exact ⟨x,y,g.join h,tr l m⟩

theorem Loses.irrefl (A : Codes) : ¬Loses A A := fun e => e.asym e

theorem Loses.left (e : Loses B C) (f : ¬Loses B A) : Loses A C := by
  rcases Loses.tri A B with d|d|d
  · rwa [d]
  · exact d.trans e
  contradiction

theorem Loses.right (e : Loses A B) (f : ¬Loses C B) : Loses A C := by
  rcases Loses.tri B C with d|d|d
  · rwa [← d]
  · exact e.trans d
  contradiction

theorem noChain (e : ¬Loses A B) (f : ¬Loses B C) : ¬Loses A C :=
  fun l => f (l.left e)

theorem sandwichPrefix (e : ¬Loses B A) (f : ¬Loses C B) (g : EarlierCode A C x y) :
    EarlierCode A B x y := by
  rcases Loses.tri A B with d|⟨i,j,h,l⟩|d
  · rw [d];exact ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  · by_cases m : BeforeCell i j x y
    · exact False.elim (f ⟨i,j,(g.sub m).rev.join h,by rw [← g.cell m];exact l⟩)
    apply earlierOf;intro a b t;apply h.cell;unfold BeforeCell at *;omega
  contradiction

def gate (A : Codes) (n y : Nat) : Codes :=
  fun j i => if i < n ∨ (i = n ∧ j < y) then A j i
             else if i = n ∧ j = y then num 0 else star 0

theorem gateBefore (A : Codes) (n y) : EarlierCode A (gate A n y) n y := by
  apply earlierOf;intro i j l;exact (if_pos l).symm

@[simp] theorem gateAt (A : Codes) (n y) : gate A n y y n = num 0 := by simp [gate]

theorem gateSame (e : EarlierCode A B n y) : gate A n y = gate B n y := by
  funext j i;unfold gate;split
  · exact e.cell (by assumption)
  rfl

theorem gateLater (l : BeforeCell n y i j) : gate A n y j i = star 0 := by
  unfold gate;unfold BeforeCell at l
  split
  · omega
  split
  · omega
  rfl

theorem traceMin (M : Rows) {h : Nat} (u j i) : ¬lt (trace M h u j i) (star 0) := by
  unfold trace edge;split
  · simp [lt]
  split <;> simp [lt]

theorem gateLoss (e : Loses (trace M h u) (gate A n y)) :
    Loss (trace M h u) (gate A n y) (n+1) := by
  obtain ⟨i,j,f⟩ := e
  by_cases l : i < n+1
  · exact ⟨i,j,l,f⟩
  have b := f.2
  rw [gateLater (show BeforeCell n y i j from .inl (by omega))] at b
  exact False.elim (traceMin _ _ _ _ b)

theorem ptrLe (e : dad M y x = dad M y q) : ptr M y x ≤ q := by
  unfold ptr;rw [e];exact ptrBound _ _ _

theorem gateStart (g : ptr M y (q+n) ≤ q) (pos : 0 < n) :
    Loses (trace M y q) (gate (trace M y q) n y) := by
  refine ⟨n,y,gateBefore _ _ _,?_⟩
  rw [gateAt];simp [trace,Nat.ne_of_gt pos,edge,g,lt]

theorem gateShort (g : ptr M y (q+n) ≤ q) (pos : 0 < n) (l : n < m) :
    Loses (gate (trace M y q) m y) (gate (trace M y q) n y) := by
  refine ⟨n,y,((gateBefore _ _ _).sub (.inl l)).rev.join (gateBefore _ _ _),?_⟩
  rw [gateAt,← (gateBefore _ _ _).cell (.inl l)]
  simp [trace,Nat.ne_of_gt pos,edge,g,lt]

theorem gateInside (lo : ¬Loses B A) (hi : Loses B (gate A n y)) :
    EarlierCode A B n y ∧ gate A n y = gate B n y ∧ ¬lt (B y n) (A y n) := by
  have h := sandwichPrefix lo (fun t => hi.asym t) (gateBefore A n y)
  exact ⟨h,gateSame h,fun t => lo ⟨n,y,h.rev,t⟩⟩

#print axioms gateInside
#print axioms gateShort
end IHMS2.Copies
