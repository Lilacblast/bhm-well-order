import IHMS2Z2.BM4HistoryBlocks
import IHMS2Z2.BM4HistoryComparison

namespace IHMS2.History
open Columns Copies Spine BHM.Engine Primrec

variable {α : Type} [Primcodable α]
variable {M : α → Rows} {n h p s r k j x : α → Nat}

theorem scanPR {bad : α → Nat → Bool} (hb : Primrec₂ bad)
    {xs : α → List Nat} (hs : Primrec s) (hx : Primrec xs) :
    Primrec fun z => useLast (bad z) (s z) (xs z) := by
  let f (z : α) (t : Nat × Option Nat) : Option Nat :=
    if bad z t.1 then none else some (t.2.getD t.1)
  have pf : Primrec₂ f :=
    Primrec.ite (Primrec.eq.comp (hb.comp fst (fst.comp snd)) (const true)) (const none)
      (option_some.comp (option_getD.comp (snd.comp snd) (fst.comp snd)))
  refine (option_getD.comp (list_foldr (h := f) hx (const none) pf) hs).of_eq ?_
  intro z
  generalize s z = a
  induction xs z generalizing a with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldr_cons,useLast]
    dsimp only [f] at *
    split
    · rfl
    exact ih v

theorem Grid.select (hm : Grid M) (hn : Primrec n) (hh : Primrec h) (hp : Primrec p)
    (hs : Primrec s) : Primrec fun z => selectRoot (M z) (n z) (h z) (p z) (s z) := by
  unfold selectRoot
  apply scanPR _ hs (list_tail.comp (hm.roots hh hp hs))
  exact compareData ((hm.pre fst).probes (hn.comp fst) (hh.comp fst) (hp.comp fst) (hs.comp fst) snd)
    ((hm.probes hn hh hp hs hs).comp fst)

end IHMS2.History
