import BHM.InsertDad

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N : Rows} {x y r d j h p w n i : Nat}

def indexOf : Option Nat → Nat
  | none => 0
  | some x => x+1

def ptr (M : Rows) : Rows := fun j x => indexOf (dad M j x)

theorem indexSome {v : Option Nat} : indexOf v = x+1 ↔ v = some x := by
  cases v <;> simp [indexOf]

theorem indexNone {v : Option Nat} : indexOf v = 0 ↔ v = none := by
  cases v <;> simp [indexOf]

theorem ptrBound (M : Rows) (j x : Nat) : ptr M j x ≤ x := by
  rw [ptr]
  cases e : dad M j x with
  | none => exact Nat.zero_le _
  | some s => exact (dadPath e).2

def Ahead (M N : Rows) (p j : Nat) :=
  SameUntil M N p ∧ ∀ a, a < j → M a p = N a p

theorem Ahead.flip (e : Ahead M N p j) : Ahead N M p j :=
  ⟨e.1.flip,fun a l => (e.2 a l).symm⟩

theorem Ahead.path (e : Ahead M N p j) :
    Copies.path M j p = Copies.path N j p := by
  apply pathEq
  intro a l x u
  rcases Nat.lt_or_eq_of_le u with q|q
  · exact e.1 _ q _
  subst x;exact e.2 _ l

theorem Ahead.ptrSmall (e : Ahead M N p j) (m : Canonical M j p) (n : Canonical N j p)
    (l : ptr M j p < ptr N j p) : M j p < N j p := by
  unfold ptr at l
  rw [m _ (Nat.le_refl _),n _ (Nat.le_refl _)]
  cases a : dad M j p <;> cases b : dad N j p <;> simp [indexOf,a,b] at l ⊢
  next x y =>
    have t := mem_of_records (dadPath b).1
    rw [← e.path] at t
    rw [← e.1 _ (dadPath b).2]
    exact insideRank (dadPath a).1 t l

theorem Ahead.ptrSame (e : Ahead M N p j) (m : Canonical M j p) (n : Canonical N j p)
    (l : ptr M j p = ptr N j p) : M j p = N j p := by
  unfold ptr at l
  rw [m _ (Nat.le_refl _),n _ (Nat.le_refl _)]
  cases a : dad M j p <;> cases b : dad N j p <;> simp [indexOf,a,b] at l ⊢
  subst_vars;exact e.1 _ (dadPath b).2 _

theorem Ahead.ptrSign (e : Ahead M N p j) (m : Canonical M j p) (n : Canonical N j p) :
    (ptr M j p = ptr N j p ↔ M j p = N j p) ∧
    (ptr M j p < ptr N j p ↔ M j p < N j p) := by
  rcases Nat.lt_trichotomy (ptr M j p) (ptr N j p) with q|q|q
  · have := e.ptrSmall m n q;omega
  · have := e.ptrSame m n q;omega
  have := e.flip.ptrSmall n m q;omega

def edge (r p : Nat) := if p ≤ r then star p else num (p-r-1)

theorem edgeSign (r x y : Nat) :
    (edge r x = edge r y ↔ x = y) ∧ (lt (edge r x) (edge r y) ↔ x < y) := by
  unfold edge; split <;> split <;> simp [lt] <;> omega

/-- Retain the complete upper root. Only the lower root fields are common. -/
def trace (M : Rows) (h r : Nat) : Codes :=
  fun j i => if i = 0 ∧ j < h then star 0 else edge r (ptr M j (r+i))

theorem traceEq (e : SameUntil M N w) (l : r+i < w) (j) :
    trace M h r j i = trace N h r j i := by simp [trace,ptr,e.dadEq l]

theorem Insert.ptrShift (a : Insert M N r d h) (l : r < x) (j) :
    ptr N j (x+d) = if ptr M j x ≤ r then ptr M j x else ptr M j x + d := by
  unfold ptr;rw [a.father l]
  cases e : dad M j x with
  | none => simp [indexOf]
  | some z =>
    simp [indexOf,jump]
    split <;> split <;> omega

theorem Insert.traceBase {k : Nat} (a : Insert M N r d h) (l : h ≤ k) :
    trace N k (r+d) = trace M k r := by
  funext j i
  by_cases z : i = 0
  · subst i
    by_cases b : j < k
    · simp [trace,b]
    have e : ptr N j (r+d) = ptr M j r := by unfold ptr;rw [a.highDad (by omega)]
    simp only [trace,Nat.add_zero,e,edge,if_pos (ptrBound M j r),
      if_pos (Nat.le_trans (ptrBound M j r) (Nat.le_add_right r d))]
  simp only [trace,z,false_and,if_false,show r+d+i = r+i+d by omega,
    a.ptrShift (by omega : r < r+i) j,edge]
  split <;> split <;> simp <;> omega

#print axioms Insert.traceBase
end IHMS2.Copies
