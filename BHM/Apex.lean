import BHM.BhmCertificate

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M : Rows} {h i j k m n p q r s u v w x y z : Nat}

def startRows (n : Nat) : Rows := fun j x => if j < n+2 then x else 0

theorem startMem (l : j ≤ n+2) (b : x ≤ y) : x ∈ path (startRows n) j y := by
  induction j with
  | zero => simp [path];omega
  | succ j ih =>
    refine rankIff.mpr ⟨ih (by omega),?_⟩
    intro z _ t
    simpa [startRows,show j < n+2 by omega] using t

theorem startDad (l : j < n+2) (x : Nat) :
    dad (startRows n) j (x+1) = some x := by
  refine dadFrom (pastMem.mpr ⟨startMem l (by omega),Nat.lt_succ_self _⟩) ?_
  intro z t
  exact Nat.le_of_lt_succ (pastMem.mp t).2

theorem startSolid (n x) : Solid (startRows n) x := by
  constructor
  intro j y _
  rcases Nat.lt_or_ge j (n+2) with l|l
  · cases y with
    | zero =>
      have e : startRows n j 0 = 0 := by simp [startRows]
      rw [dadWhenZero e];exact e
    | succ y => rw [startDad l];simp [startRows,l]
  have e : startRows n j y = 0 := if_neg (Nat.not_lt_of_ge l)
  rw [dadWhenZero e];exact e

theorem startTrace (l : n+2 ≤ h) (x y : Nat) :
    trace (startRows n) h x = trace (startRows n) h y := by
  funext j i
  rcases Nat.lt_or_ge j (n+2) with a|a
  · cases i with
    | zero => simp [trace,Nat.lt_of_lt_of_le a l]
    | succ i =>
      simp only [trace,ptr,Nat.add_succ,startDad a,indexOf,edge]
      simp <;> split <;> split <;> simp <;> omega
  have eq (v) : startRows n j v = 0 := if_neg (Nat.not_lt_of_ge a)
  simp [trace,ptr,dadWhenZero (eq _),edge,indexOf]

theorem startKept (n) : Kept (startRows n) := by
  refine ⟨startSolid n,fun x => by simp [startRows],?_⟩
  intro x h q e r _
  rcases Nat.lt_or_ge h (n+2) with l|l
  · have b := e.near.1.chain.rank ((startSolid n x).canon h)
    have := e.near.2.1
    simp [startRows,l] at b
    omega
  rw [startTrace l r x]
  exact Loses.irrefl _

theorem startTwo (n) : cols (startRows n) 0 2 = [zero,ones (n+2)] := by
  have a : (fun j => startRows n j 0) = zero := by funext j;simp [startRows,zero]
  change [fun j => startRows n j 0, fun j => startRows n j 1] = _
  rw [a];rfl

#print axioms startKept
end IHMS2.Copies
