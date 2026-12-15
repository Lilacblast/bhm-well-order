import IHMS2Z2.BM4HistoryGrid

/-! Candidate roots, actual copy cells, and the full trial comparison word. -/
namespace IHMS2.History

open Columns Copies Spine BHM.Engine Primrec

variable {α β : Type} [Primcodable α] [Primcodable β]

variable {M : α → Rows} {n h p s r k j x : α → Nat}

theorem Grid.padded (hm : Grid M) (hn : Primrec n) (hx : Primrec x) :
    Primrec fun z => pad (n z) (fun i => M z i (x z)) :=
  list_map (g := fun z i => M z i (x z)) (list_range.comp hn)
    ((hm.pre fst).cell snd (hx.comp fst))

theorem Grid.copy (hm : Grid M) (hh : Primrec h) (hp : Primrec p) (hs : Primrec s)
    (hr : Primrec r) (hk : Primrec k) :
    Grid fun z => bx (M z) (h z) (p z) (s z) (r z) (k z) := by
  have m : Grid (fun z : α × Nat × Nat => M z.1) := hm.pre fst
  have i : Primrec (fun z : α × Nat × Nat => r z.1 + z.2.2) :=
    nat_add.comp (hr.comp fst) (snd.comp snd)
  have f := m.hit (hh.comp fst) (hp.comp fst) (hs.comp fst) (hr.comp fst) (fst.comp snd) i
  have u := m.cell (fst.comp snd) (hp.comp fst)
  have v := m.cell (fst.comp snd) (hr.comp fst)
  exact ⟨nat_add.comp (m.cell (fst.comp snd) i)
    (Primrec.ite (Primrec.eq.comp f (const true))
      (nat_mul.comp (hk.comp fst) (Primrec.ite (nat_lt.comp (fst.comp snd) (hh.comp fst))
        (nat_sub.comp u v) (const 0))) (const 0))⟩

theorem Grid.columns (hm : Grid M) (hn : Primrec n) (hr : Primrec r) (hk : Primrec k) :
    Primrec fun z => pack (n z) (cols (M z) (r z) (k z)) := by
  simp only [pack, cols, List.map_map, Function.comp_def]
  exact list_map (g := fun z i => pad (n z) (fun j => M z j (r z+i))) (list_range.comp hk)
    ((hm.pre fst).padded (hn.comp fst) (nat_add.comp (hr.comp fst) snd))

theorem packedAppend {A B : α → Matrix}
    (ha : Primrec fun z => pack (n z) (A z)) (hb : Primrec fun z => pack (n z) (B z)) :
    Primrec fun z => pack (n z) (A z ++ B z) :=
  (list_append.comp ha hb).of_eq fun _ => by simp [pack]

theorem Grid.probes (hm : Grid M) (hn : Primrec n) (hh : Primrec h) (hp : Primrec p)
    (hs : Primrec s) (hr : Primrec r) :
    Primrec fun z => probe (M z) (n z) (h z) (p z) (s z) (r z) :=
  packedAppend (hm.columns hn (const 0) hp)
    ((hm.copy hh hp hs hr (const 1)).columns hn (const 0) (Primrec.succ.comp (nat_sub.comp hp hr)))

end IHMS2.History
