import BHM.EngineChoice

namespace BHM.Engine
open IHMS2 IHMS2.Columns IHMS2.Copies IHMS2.Spine
variable {M N : Rows} {L R : Matrix} {p n k i j s r d t x y h u w m : Nat}

noncomputable def streamB (M : Rows) (h p s r : Nat) : Rows :=
  fun j i => copy M h p s r (i/(p-r)+1) j (i%(p-r))

def repeatBlocks (M : Rows) (h p s r k : Nat) :=
  (List.range k).flatMap fun i => cols (bx M h p s r (i+1)) 0 (p-r)

theorem blockAt (M : Rows) (h p s r k) :
    cols (streamB M h p s r) (k*(p-r)) (p-r) = cols (bx M h p s r (k+1)) 0 (p-r) := by
  unfold cols
  apply List.map_congr_left
  intro i m
  have d : loc (p-r) (k*(p-r)+i) = (k,i) := locFlat (v:=(k,i)) (List.mem_range.mp m)
  have q : (k*(p-r)+i)/(p-r) = k := congrArg Prod.fst d
  have t : (k*(p-r)+i)%(p-r) = i := congrArg Prod.snd d
  funext j
  rw [streamB,q,t,bxEq,Nat.zero_add]

theorem repeatEq (M : Rows) (h p s r k) :
    repeatBlocks M h p s r k = cols (streamB M h p s r) 0 (k*(p-r)) := by
  induction k with
  | zero => simp [repeatBlocks,cols]
  | succ k ih =>
    rw [Nat.succ_mul,colsAdd,Nat.zero_add,blockAt,← ih]
    simp only [repeatBlocks,List.range_succ,List.flatMap_append,List.flatMap_singleton]


def emitBlocks (M : Rows) (h p s r k : Nat) : Matrix :=
  cols M 0 p ++ repeatBlocks M h p s r k

theorem emitEq (M : Rows) (h p s r k) : emitBlocks M h p s r k = expansion M h p s r k := by
  rw [emitBlocks,repeatEq];rfl

theorem emitBelow (a : Fits M (p+1) n) (l : h < n) (b : r ≤ p) (s k) :
    Below n (emitBlocks M h p s r k) := by
  intro c m
  rcases List.mem_append.mp m with t|t
  · exact colsBelow a (by omega : 0+p ≤ p+1) c t
  obtain ⟨i,_,u⟩ := List.mem_flatMap.mp t
  rw [bxEq] at u
  exact colsBelow (copyBelow a l b s (i+1)) (by omega : 0+(p-r) ≤ p-r+1) c u

/-- BHM deletes just the highest zero row on a nontrivial expansion. -/
def storeWidth (n : Nat) (L : Matrix) : Nat :=
  if 1 < n ∧ L.all (fun c => c (n-1) == 0) then n-1 else n

theorem widthPositive (l : 0 < n) (L) : 0 < storeWidth n L := by
  unfold storeWidth;split <;> omega

theorem reduced (t : Below n L) : Below (storeWidth n L) L := by
  unfold storeWidth
  split
  next a =>
    intro c q j l
    rcases Nat.eq_or_lt_of_le l with rfl|b
    · exact beq_iff_eq.mp (List.all_eq_true.mp a.2 c q)
    exact t c q j (by omega)
  exact t

def expand (M : Rows) (n p k : Nat) : Data :=
  match pivot M n p with
  | none => pack n (cols M 0 p)
  | some h =>
    match parent M h p with
    | none => []
    | some s =>
      let r := selectRoot M n h p s
      let out := emitBlocks M h p s r k
      pack (storeWidth n out) out

theorem expandCorrect (a : Fits M (p+1) n) (pos : 0 < n) (g : Solid N p)
    (o : Indexed N M p) (k) :
    proper (expand M n p k) ∧ Next M p k (read (expand M n p k)) := by
  unfold expand
  cases e : pivot M n p with
  | none =>
    have z := (pivotNone a).mp e
    refine ⟨properPack pos _,?_⟩
    change Next M p k (read (pack n (cols M 0 p)))
    rw [packId (colsBelow a (by omega : 0+p ≤ p+1))]
    exact .pop (fun j => congrFun z j)
  | some h =>
    obtain ⟨l,ac⟩ := pivotSome a e
    dsimp only
    rw [parentEq]
    have eq := o.parent (Nat.le_refl p) h
    cases d : dad M h p with
    | none =>
      have c := g.canon (h+1) p (Nat.le_refl p)
      rw [eq,d,o.data _ (Nat.le_refl p)] at c
      exact False.elim (Nat.ne_of_gt ac.1 c)
    | some s =>
      have t := bhRootsFirst (g.canon _) (eq.trans d)
      rw [o.rootList g d] at t
      have pick := selectCorrect a l d t
      have b := Nat.le_of_lt (((o.pick g d pick).tmp.candidate (g.canon _) (eq.trans d)).1)
      have f := emitBelow a l b s k
      let out := emitBlocks M h p s (selectRoot M n h p s) k
      change proper (pack (storeWidth n out) out) ∧ Next M p k (read (pack (storeWidth n out) out))
      refine ⟨properPack (widthPositive pos _) _,?_⟩
      unfold out
      rw [packId (reduced f),emitEq]
      exact .copy h s _ ac d pick

#print axioms expandCorrect
end BHM.Engine
