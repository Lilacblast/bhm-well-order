import BHM.EngineParents

namespace BHM.Engine
open IHMS2 IHMS2.Columns IHMS2.Copies IHMS2.Spine
variable {M : Rows} {L R : Matrix} {p n k i j s r d t x y h u w m : Nat}

def candidates (M : Rows) (h p s : Nat) :=
  (ancestry M h p).tail.filter fun r =>
    decide (indexOf (parent M h s) ≤ r ∧ parent M h r = parent M h s)

theorem candidates_eq (M : Rows) (h p s : Nat) :
    candidates M h p s = roots M h p s := by
  simp only [candidates,roots,pastWalk,parentEq]

def hits (M : Rows) (h p s r j x : Nat) : Bool :=
  (walk (parent M j) (x+1) x).any fun z => decide (r ≤ z) && (candidates M h p s).contains z

theorem hits_eq (M : Rows) (h p s r j x : Nat) :
    hits M h p s r j x = true ↔ ascending M h p s r j x := by
  simp only [hits,List.any_eq_true,anEq,Bool.and_eq_true,decide_eq_true_eq,
    List.contains_iff_mem,candidates_eq,ascending]
  exact ⟨fun ⟨z,a,b,c⟩ => ⟨z,c,b,a⟩,fun ⟨z,a,b,c⟩ => ⟨z,c,b,a⟩⟩

def bx (M : Rows) (h p s r k : Nat) : Rows := fun j i =>
  M j (r+i) + if hits M h p s r j (r+i)
    then k * (if j < h then M j p - M j r else 0) else 0

theorem bxEq (M : Rows) (h p s r k : Nat) : bx M h p s r k = copy M h p s r k := by
  funext j i
  unfold bx copy
  split
  next a => rw [if_pos ((hits_eq ..).mp a)]
  next a => rw [if_neg (mt (hits_eq ..).mpr a)]

theorem copyBelow (a : Fits M (p+1) n) (l : h < n) (b : r ≤ p) (s k) :
    Fits (copy M h p s r k) (p-r+1) n := by
  intro i bound j high
  simp [copy,a _ (by omega : r+i < p+1) _ high,show ¬j < h by omega]

def probe (M : Rows) (n h p s r : Nat) : Data :=
  pack n (cols M 0 p ++ cols (bx M h p s r 1) 0 (p-r+1))

theorem probe_eq (a : Fits M (p+1) n) (l : h < n) (b : r ≤ p) (s) :
    read (probe M n h p s r) = expansionAppend M h p s r := by
  rw [probe,bxEq,expansionAppend]
  apply packId
  intro c z
  rcases List.mem_append.mp z with u|u
  · exact colsBelow a (by omega : 0+p ≤ p+1) c u
  exact colsBelow (copyBelow a l b s 1) (by omega : 0+(p-r+1) ≤ p-r+1) c u

def reject (M : Rows) (n h p s r : Nat) :=
  matLT (probe M n h p s r) (probe M n h p s s)

theorem reject_eq (a : Fits M (p+1) n) (l : h < n) (sp : s < p) (rp : r < p) :
    reject M n h p s r = true ↔ fails M h p s r := by
  have pos : 0 < n := by omega
  have ok (r) : proper (probe M n h p s r) := properPack pos _
  rw [reject,matSign (ok r) (ok s),
    probe_eq a l (Nat.le_of_lt rp),probe_eq a l (Nat.le_of_lt sp)]
  rfl

def useLast (f : Nat → Bool) (current : Nat) : List Nat → Nat
  | [] => current
  | r::rs => if f r then current else useLast f r rs

theorem useLast_eq {xs : List Nat} {f : Nat → Bool} {t : Nat → Prop}
    (a : ∀ r ∈ xs, f r = true ↔ t r) (x) : useLast f x xs = scan t x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons z zs ih =>
    rw [useLast,scan]
    split
    next u => rw [if_pos ((a _ List.mem_cons_self).mp u)]
    next u =>
      rw [if_neg (mt (a _ List.mem_cons_self).mpr u)]
      exact ih (fun _ m => a _ (List.mem_cons_of_mem _ m)) z

def selectRoot (M : Rows) (n h p s : Nat) :=
  useLast (reject M n h p s) s (candidates M h p s).tail

theorem selectCorrect (a : Fits M (p+1) n) (l : h < n) (d : dad M h p = some s)
    (b : ∃ rs, roots M h p s = s::rs) : Pick M h p s (selectRoot M n h p s) := by
  obtain ⟨rs,u⟩ := b
  refine ⟨rs,u,?_⟩
  rw [selectRoot,candidates_eq,u,List.tail_cons]
  apply useLast_eq
  intro r m
  have z : r ∈ roots M h p s := u.symm ▸ List.mem_cons_of_mem _ m
  exact reject_eq a l (dadPath d).2 (roots_mem.mp z).2.1

#print axioms selectCorrect
end BHM.Engine
