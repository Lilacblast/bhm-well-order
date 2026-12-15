import IHMS2Z2.BM4HistorySelect

/-! Primitive recursion for the actual expansion, including all fallback branches. -/
namespace IHMS2.History

open Columns Copies Spine BHM.Engine Primrec

variable {α β : Type} [Primcodable α] [Primcodable β]

variable {M : α → Rows} {n h p s r k j x : α → Nat}

def getB (M : Rows) (h p s r i : Nat) := cols (bx M h p s r i) 0 (p-r)

theorem Grid.oneBlock (hm : Grid M) (hn : Primrec n) (hh : Primrec h) (hp : Primrec p)
    (hs : Primrec s) (hr : Primrec r) (hk : Primrec k) :
    Primrec fun z => pack (n z) (getB (M z) (h z) (p z) (s z) (r z) (k z)) :=
  (hm.copy hh hp hs hr hk).columns hn (const 0) (nat_sub.comp hp hr)

theorem Grid.repeated (hm : Grid M) (hn : Primrec n) (hh : Primrec h) (hp : Primrec p)
    (hs : Primrec s) (hr : Primrec r) (hk : Primrec k) :
    Primrec fun z => pack (n z) (repeatBlocks (M z) (h z) (p z) (s z) (r z) (k z)) := by
  refine (list_flatMap (g := fun z i =>
      pack (n z) (getB (M z) (h z) (p z) (s z) (r z) (i+1))) (list_range.comp hk)
    ((hm.pre fst).oneBlock (hn.comp fst) (hh.comp fst) (hp.comp fst) (hs.comp fst)
      (hr.comp fst) (Primrec.succ.comp snd))).of_eq ?_
  intro z
  simp [pack, repeatBlocks, getB, List.map_flatMap]

theorem storedSize {A : α → Matrix} (hn : Primrec n)
    (ha : Primrec fun z => pack (n z) (A z)) :
    Primrec fun z => storeWidth (n z) (A z) := by
  have rel : PrimrecRel (fun (v : Vec) (z : α) => unpad v (n z - 1) = 0) :=
    Primrec.eq.comp (option_getD.comp (list_getElem?.comp fst
      (nat_sub.comp (hn.comp snd) (const 1))) (const 0)) (const 0)
  have prop := (nat_lt.comp (const 1) hn).and (rel.forall_mem_list.comp ha Primrec.id)
  refine (Primrec.ite prop (nat_sub.comp hn (const 1)) hn).of_eq ?_
  intro z
  unfold storeWidth
  by_cases l : 1 < n z
  · simp [pack,List.all_eq_true,l,padAt _ (show n z - 1 < n z by omega)]
  simp [l]

theorem Grid.connected (hm : Grid M) (hn : Primrec n) (hh : Primrec h) (hp : Primrec p)
    (hs : Primrec s) (hr : Primrec r) (hk : Primrec k) :
    Primrec fun z => pack (n z) (emitBlocks (M z) (h z) (p z) (s z) (r z) (k z)) :=
  packedAppend (hm.columns hn (const 0) hp) (hm.repeated hn hh hp hs hr hk)

theorem branch {b : α → Option Nat} {A : α → Data} {B : α → Nat → Data}
    (hb : Primrec b) (ha : Primrec A) (hc : Primrec₂ B) :
    Primrec fun z => match b z with
      | none => A z
      | some i => B z i :=
  (opt hb ha hc).of_eq fun z => by cases b z <;> rfl

theorem Grid.expanded (hm : Grid M) (hn : Primrec n) (hp : Primrec p) (hk : Primrec k) :
    Primrec fun z => expand (M z) (n z) (p z) (k z) := by
  unfold expand
  apply branch (hm.pivots hn hp) (hm.columns hn (const 0) hp)
  change Primrec (fun z : α × Nat => _)
  apply branch ((hm.pre fst).parents snd (hp.comp fst)) (const [])
  change Primrec (fun z : (α × Nat) × Nat => _)
  have data := hm.pre (β := (α × Nat) × Nat) (fst.comp fst)
  have n' := hn.comp (α := (α × Nat) × Nat) (fst.comp fst)
  have p' := hp.comp (α := (α × Nat) × Nat) (fst.comp fst)
  have h' : Primrec (fun z : (α × Nat) × Nat => z.1.2) := snd.comp fst
  have r' := data.select n' h' p' snd
  have a := data.connected n' h' p' snd r' (hk.comp (fst.comp fst))
  exact data.connected (storedSize n' a) h' p' snd r' (hk.comp (fst.comp fst))

end IHMS2.History
