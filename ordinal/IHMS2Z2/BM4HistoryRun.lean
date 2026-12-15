import IHMS2Z2.BM4HistoryExpansion

/-! A code for an arbitrary finite expansion history, starting at the limit. -/
namespace IHMS2.History

open Columns Copies Spine BHM.Engine Primrec

variable {α : Type} [Primcodable α]

theorem widthPR {a : α → Data} (ha : Primrec a) : Primrec fun z => width (a z) := by
  refine (list_foldr (h := fun _ t => max t.1.length t.2) ha (const 0)
    (nat_max.comp (list_length.comp (fst.comp snd)) (snd.comp snd))).of_eq ?_
  intro z
  induction a z with
  | nil => rfl
  | cons x l ih => rw [List.foldr_cons,ih,width]

theorem seedPR {n : α → Nat} (hn : Primrec n) :
    Primrec fun z => pack (n z) [zero,ones (n z)] := by
  have zeroes := list_map (g := fun (_ : α) (_ : Nat) => (0 : Nat))
    (list_range.comp hn) (Primrec₂.const 0)
  have one : Primrec (fun z => pad (n z) (ones (n z))) :=
    list_map (g := fun z i => ones (n z) i) (list_range.comp hn)
      (Primrec.ite (nat_lt.comp snd (hn.comp fst)) (const 1) (const 0))
  exact list_cons.comp zeroes (list_cons.comp one (const []))

theorem stepPR : Primrec₂ step := by
  have follow : Primrec (fun z : (Option Data × Nat) × Data =>
      if z.2.length = 0 then ([] : Data) else expandArray z.2 z.1.2) :=
    Primrec.ite (Primrec.eq.comp (list_length.comp snd) (const 0)) (const [])
      ((gridOfData snd).expanded (widthPR snd) (nat_sub.comp (list_length.comp snd) (const 1))
        (snd.comp fst))
  refine (opt (f := fun z a => some (if a.length = 0 then [] else expandArray a z.2))
    fst (option_some.comp (seedPR (Primrec.succ.comp snd))) (option_some.comp follow)).of_eq ?_
  rintro ⟨_|(_|⟨v,vs⟩),k⟩ <;> rfl

def run (l : List Nat) := l.foldl step none

theorem runPR : Primrec run :=
  list_foldl (h := fun _ t => step t.1 t.2) Primrec.id (const none)
    (stepPR.comp (fst.comp snd) (snd.comp snd))

theorem reached (l : List Nat) : Reach (run l) := by
  suffices ∀ X, Reach X → Reach (l.foldl step X) from this _ .top
  induction l with
  | nil => exact fun _ a => a
  | cons k l ih => exact fun _ a => ih _ (.more k a)

theorem coded {X : Option Data} (h : Reach X) : ∃ l, run l = X := by
  induction h with
  | top => exact ⟨[],rfl⟩
  | more k _ ih =>
    obtain ⟨l,rfl⟩ := ih
    exact ⟨l ++ [k],by simp [run,List.foldl_append]⟩

def raw (i : Nat) := (run ((Encodable.decode i : Option (List Nat)).getD [])).getD []

theorem rawPR : Primrec raw :=
  option_getD.comp (runPR.comp (option_getD.comp Primrec.decode (const []))) (const [])

theorem rawReach (i : Nat) : Reach (some (raw i)) := by
  unfold raw
  generalize e : (Encodable.decode i : Option (List Nat)).getD [] = l
  have d := reached l
  cases r : run l with
  | none => exact reachZero
  | some a => rw [r] at d; exact d

theorem rawOnto {A : Matrix} (s : BHM.Standard (some A)) :
    ∃ i, BHM.Engine.read (raw i) = A := by
  obtain ⟨X,t,e⟩ := reachIff.mp s
  obtain ⟨l,rfl⟩ := coded t
  refine ⟨Encodable.encode l,?_⟩
  simp only [raw, Encodable.encodek, Option.getD_some]
  cases r : run l with
  | none => rw [r] at e; cases e
  | some a => rw [r] at e; exact Option.some.inj e

end IHMS2.History
