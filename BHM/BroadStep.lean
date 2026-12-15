import BHM.Apex

namespace IHMS2.Copies
open Columns Spine
variable {M : Rows} {w h p s r k n i : Nat} {L N : Matrix}

theorem colsEnd (M : Rows) (p : Nat) :
    cols M 0 (p+1) = cols M 0 p ++ [fun j => M j p] := by
  rw [colsAdd,Nat.zero_add,stepCols];rfl

@[simp] theorem rowsCols (L : Matrix) : cols (rows L) 0 L.length = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,stepCols]
    have eq : cols (rows (x::xs)) (0+1) xs.length = cols (rows xs) 0 xs.length := by
      simp [cols,rows,Nat.add_comm 1]
    rw [eq,ih];rfl


theorem blockFirst (g : Solid M p) (e : dad M h p = some s)
    (u : Tmp M h p s r) :
    (fun j => blockStream M h p s r j 0) =
      rootCopy h (fun j => M j p) (fun j => M j r) := by
  funext j
  have rp := (u.candidate (g.canon h) e).1
  simp only [blockStream,Nat.zero_div,Nat.zero_mod,actualColumn (g.canon h) e u,
    liveZero,and_true,delta,drop,Nat.add_zero,Nat.add_sub_of_le (Nat.le_of_lt rp),rootCopy]
  split
  next l =>
    have := insideRank (priorRows u.2 l) (memLast M j p) rp
    omega
  simp

theorem blockCopies (g : Solid M p) (e : dad M h p = some s)
    (u : Tmp M h p s r) (i n) :
    copies h (fun j => M j p) (fun j => M j r) (cols M r (p-r))
      (cols (blockStream M h p s r) i n) := by
  classical
  have rp := (u.candidate (g.canon h) e).1
  intro x a
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp a
  let m := (i+t)%(p-r)
  refine ⟨fun j => M j (r+m),List.mem_map.mpr ⟨m,List.mem_range.mpr
    (Nat.mod_lt _ (Nat.sub_pos_of_lt rp)),rfl⟩,(i+t)/(p-r)+1,
    fun j => if Live (drop M r) j m then 1 else 0,?_⟩
  funext j
  simp only [blockStream,actualColumn (g.canon h) e u,copyCol,m,delta,
    drop,Nat.add_zero,Nat.add_sub_of_le (Nat.le_of_lt rp)]
  by_cases low : j < h
  · by_cases y : Live (drop M r) j ((i+t)%(p-r)) <;> simp [low,y]
  simp [low]


theorem broadStep (g : Solid M p) (active : Active h (fun j => M j p))
    (e : dad M h p = some s) (pick : BPicked M h p s r) (k) :
    Step (cols M 0 (p+1)) (output M h p s r k) := by
  rw [colsEnd]
  have u := pick.tmp
  have l := (u.candidate (g.canon h) e).1
  have split : cols M 0 p = cols M 0 r ++ cols M r (p-r) := by
    simpa only [Nat.add_sub_of_le (Nat.le_of_lt l),Nat.zero_add] using colsAdd M 0 r (p-r)
  rw [output]
  cases a : k*(p-r) with
  | zero => simp [cols];exact .drop _ _
  | succ n =>
    rw [stepCols,blockFirst g e u,split]
    have tail := blockCopies g e u 1 n
    cases expr : p-r with
    | zero => omega
    | succ b =>
      rw [expr,stepCols] at tail
      rw [stepCols]
      exact .copy _ _ _ _ _ _ active tail


#print axioms broadStep
end IHMS2.Copies
