import IHMS2Z2.BM4HistoryLists

namespace IHMS2.History
open BHM.Engine Primrec
variable {α : Type} [Primcodable α]

private def outerStep (n : Nat) (w : Data) (t : Vec × Data × Bool) : Bool :=
  let i := n - (t.2.1.length + 1)
  let y := w[i]?.getD []
  decide (i < w.length) && (vLT t.1 y || (t.1 == y && t.2.2))

private theorem outerStep_valid (n : Nat) (w v : Data) (h : v.length ≤ n) :
    List.recOn (motive := fun _ => Bool) v (decide (n < w.length))
      (fun x xs r => outerStep n w (x,xs,r)) = List.lex v (w.drop (n - v.length)) vLT := by
  induction v with
  | nil =>
    simp only [List.length_nil, Nat.sub_zero]
    by_cases e : n < w.length
    · rw [List.drop_eq_getElem_cons e]
      simp [List.lex,e]
    · rw [List.drop_eq_nil_of_le (by omega)]
      simp [List.lex,e]
  | cons x xs ih =>
    simp only [List.length_cons] at h
    change outerStep n w (x, xs, _) = List.lex (x::xs) (w.drop (n - (xs.length + 1))) vLT
    unfold List.recOn at ih
    rw [ih (by omega)]
    by_cases e : n - (xs.length+1) < w.length
    · rw [List.drop_eq_getElem_cons e]
      rw [show n - (xs.length+1)+1 = n - xs.length by omega]
      simp [outerStep, e, List.lex]
    · rw [List.drop_eq_nil_of_le (by omega : w.length ≤ n - (xs.length+1))]
      simp [outerStep, e, List.lex]

theorem outerLex {u v : α → Data} (hu : Primrec u) (hv : Primrec v) :
    Primrec fun z => List.lex (u z) (v z) vLT := by
  refine (list_rec (h := fun z => outerStep (u z).length (v z)) hu
    (nat_lt.decide.comp (list_length.comp hu) (list_length.comp hv)) ?_).of_eq ?_
  · have idx : Primrec (fun z : α × Vec × Data × Bool =>
        (u z.1).length - (z.2.2.1.length + 1)) :=
      nat_sub.comp (list_length.comp (hu.comp fst))
        (Primrec.succ.comp (list_length.comp (fst.comp (snd.comp snd))))
    have y := option_getD.comp (list_getElem?.comp (hv.comp fst) idx) (const [])
    exact (dom_bool₂ Bool.and).comp (nat_lt.decide.comp idx (list_length.comp (hv.comp fst)))
      ((dom_bool₂ Bool.or).comp (lex (fst.comp snd) y)
        ((dom_bool₂ Bool.and).comp (same (fst.comp snd) y) (snd.comp (snd.comp snd))))
  · intro z
    simpa only [Nat.sub_self, List.drop_zero] using
      outerStep_valid (u z).length (v z) (u z) le_rfl


theorem cleaning {v : α → Vec} (p : Primrec v) : Primrec fun z => clean (v z) := by
  refine (list_foldr (h := fun _ t => if t.1 = 0 ∧ t.2 = ([] : Vec) then [] else t.1 :: t.2)
    p (const []) (Primrec.ite ((Primrec.eq.comp (fst.comp snd) (const 0)).and
      (Primrec.eq.comp (snd.comp snd) (const []))) (const [])
        (list_cons.comp (fst.comp snd) (snd.comp snd)))).of_eq ?_
  intro z
  induction v z with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,ih,clean]

theorem trimming {v : α → Vec} (p : Primrec v) : Primrec fun z => trim (v z) := by
  refine (opt (f := fun z i => i :: clean (v z).tail) (list_head?.comp p) (const [])
    (list_cons.comp snd (cleaning (list_tail.comp (p.comp fst))))).of_eq ?_
  intro z
  cases v z <;> rfl

theorem compareData {u v : α → Data} (a : Primrec u) (b : Primrec v) :
    Primrec fun z => matLT (u z) (v z) :=
  outerLex (list_map (g := fun _ => trim) a (trimming snd))
    (list_map (g := fun _ => trim) b (trimming snd))

end IHMS2.History
