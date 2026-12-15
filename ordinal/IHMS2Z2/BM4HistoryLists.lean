import BHM.ArrayOrder
import Mathlib.Computability.Primrec.List

/-! Primitive recursion on the finite lists used by the BHM evaluator. -/
namespace IHMS2.History

open Columns Copies Spine BHM.Engine Primrec

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem same [BEq β] [LawfulBEq β] {u v : α → β} (hu : Primrec u) (hv : Primrec v) :
    Primrec fun z => u z == v z := by
  classical
  exact ((Primrec.eq.comp hu hv).decide).of_eq (fun z => by apply Bool.eq_iff_iff.mpr; simp)

theorem keep {u : α → List β} {p : α → β → Bool} (hu : Primrec u) (hp : Primrec₂ p) :
    Primrec fun z => (u z).filter (p z) := by
  refine (list_foldr (h := fun z t => _root_.cond (p z t.1) (t.1 :: t.2) t.2) hu (const [])
    (Primrec.cond (hp.comp fst (fst.comp snd))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd))).of_eq ?_
  intro z
  induction u z with
  | nil => rfl
  | cons x xs ih => cases h : p z x <;> simp [List.filter, h, ih]

theorem find {u : α → List β} {p : α → β → Bool} (hu : Primrec u) (hp : Primrec₂ p) :
    Primrec fun z => (u z).find? (p z) := by
  exact (list_head?.comp (keep hu hp)).of_eq (fun z => by simp)

theorem any {u : α → List β} {p : α → β → Bool} (hu : Primrec u) (hp : Primrec₂ p) :
    Primrec fun z => (u z).any (p z) := by
  exact (option_isSome.comp (find hu hp)).of_eq (fun z => by apply Bool.eq_iff_iff.mpr; simp)

theorem opt {u : α → Option β} {g : α → γ} {f : α → β → γ}
    (hu : Primrec u) (hg : Primrec g) (hf : Primrec₂ f) :
    Primrec fun z => (u z).elim (g z) (f z) :=
  (option_casesOn hu hg hf).of_eq fun z => by cases u z <;> rfl

theorem last {u : α → List β} (hu : Primrec u) :
    Primrec fun z => (u z).getLast? :=
  (list_head?.comp (list_reverse.comp hu)).of_eq fun z => by simp

theorem penultimate {u : α → List β} (hu : Primrec u) :
    Primrec fun z => (u z).dropLast.getLast? :=
  (list_head?.comp (list_tail.comp (list_reverse.comp hu))).of_eq fun z => by
    rw [List.tail_reverse, List.head?_reverse]

theorem minimum {u : α → List Nat} (hu : Primrec u) :
    Primrec fun z => (u z).min? := by
  refine (list_foldr (h := fun _ t => some (Option.elim t.2 t.1 (min t.1))) hu
    (const (none : Option Nat)) (option_some.comp
      (opt (snd.comp snd) (fst.comp snd) (nat_min.comp (fst.comp (snd.comp fst)) snd)))).of_eq ?_
  intro z
  induction u z with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, List.min?_cons, ih]

theorem maximum {u : α → List Nat} (hu : Primrec u) :
    Primrec fun z => (u z).max? := by
  refine (list_foldr (h := fun _ t => some (Option.elim t.2 t.1 (max t.1))) hu
    (const (none : Option Nat)) (option_some.comp
      (opt (snd.comp snd) (fst.comp snd) (nat_max.comp (fst.comp (snd.comp fst)) snd)))).of_eq ?_
  intro z
  induction u z with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, List.max?_cons, ih]

private def cmpStep (n : Nat) (w : Vec) (t : Nat × Vec × Bool) : Bool :=
  let i := n - (t.2.1.length + 1)
  let y := w[i]?.getD 0
  decide (i < w.length) && (decide (t.1 < y) || (t.1 == y && t.2.2))

private theorem cmpStep_valid (n : Nat) (w v : Vec) (h : v.length ≤ n) :
    List.recOn (motive := fun _ => Bool) v (decide (n < w.length))
      (fun x xs r => cmpStep n w (x,xs,r)) = vLT v (w.drop (n - v.length)) := by
  induction v with
  | nil =>
    simp only [List.length_nil, Nat.sub_zero]
    by_cases e : n < w.length
    · rw [List.drop_eq_getElem_cons e]
      simp [vLT,List.lex,e]
    · rw [List.drop_eq_nil_of_le (by omega)]
      simp [vLT,List.lex,e]
  | cons x xs ih =>
    simp only [List.length_cons] at h
    change cmpStep n w (x, xs, _) = vLT (x::xs) (w.drop (n - (xs.length + 1)))
    unfold List.recOn at ih
    rw [ih (by omega)]
    by_cases e : n - (xs.length+1) < w.length
    · rw [List.drop_eq_getElem_cons e]
      rw [show n - (xs.length+1)+1 = n - xs.length by omega]
      simp [cmpStep, e, vLT, List.lex]
    · rw [List.drop_eq_nil_of_le (by omega : w.length ≤ n - (xs.length+1))]
      simp [cmpStep, e, vLT, List.lex]

theorem lex {u v : α → Vec} (hu : Primrec u) (hv : Primrec v) :
    Primrec fun z => vLT (u z) (v z) := by
  refine (list_rec (h := fun z => cmpStep (u z).length (v z)) hu
    (nat_lt.decide.comp (list_length.comp hu) (list_length.comp hv)) ?_).of_eq ?_
  · have idx : Primrec (fun z : α × Nat × Vec × Bool =>
        (u z.1).length - (z.2.2.1.length + 1)) :=
      nat_sub.comp (list_length.comp (hu.comp fst))
        (Primrec.succ.comp (list_length.comp (fst.comp (snd.comp snd))))
    have y := option_getD.comp (list_getElem?.comp (hv.comp fst) idx) (const 0)
    exact (dom_bool₂ Bool.and).comp (nat_lt.decide.comp idx (list_length.comp (hv.comp fst)))
      ((dom_bool₂ Bool.or).comp (nat_lt.decide.comp (fst.comp snd) y)
        ((dom_bool₂ Bool.and).comp (same (fst.comp snd) y) (snd.comp (snd.comp snd))))
  · intro z
    simpa only [Nat.sub_self, List.drop_zero] using
      cmpStep_valid (u z).length (v z) (u z) le_rfl

end IHMS2.History
