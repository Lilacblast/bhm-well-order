import BHM.Expansion

namespace BHM
open IHMS2 IHMS2.Columns IHMS2.Copies
variable {M Y : Rows} {a b h p n s x y r k j v w : Nat}

theorem belowCut {xs : List Nat} (a b : Nat) (e : ∀ x ∈ xs, x < b) :
    choose b a xs = a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [choose,if_neg (Nat.not_le_of_gt (e x List.mem_cons_self))]
    exact ih (fun _ m => e _ (List.mem_cons_of_mem _ m))

theorem scan_eq {xs : List Nat} {f t : Nat → Prop}
    (ord : (s::xs).Pairwise (· > ·)) (same : ∀ r ∈ xs, f r ↔ t r) :
    scan f s xs = choose (excluded t xs) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp ord
    have l : x < s := a _ List.mem_cons_self
    have small := (List.pairwise_cons.mp b).1
    by_cases bad : f x
    · rw [scan,if_pos bad,excluded,if_pos ((same _ List.mem_cons_self).mp bad)]
      symm
      apply belowCut
      intro y m
      rcases List.mem_cons.mp m with e|e
      · omega
      exact Nat.lt_succ_of_lt (small _ e)
    rw [scan,if_neg bad,excluded,if_neg (mt (same x List.mem_cons_self).mpr bad),
      choose,if_pos (excludedBound small),Nat.min_eq_right (Nat.le_of_lt l)]
    exact ih b (fun _ m => same _ (List.mem_cons_of_mem _ m))

theorem Indexed.pick (o : Indexed M Y p) (g : Solid M p) (e : dad Y h p = some s)
    (a : Pick Y h p s r) : BPicked M (h+1) p s r := by
  obtain ⟨rs,u,rfl⟩ := a
  have d := (o.parent (Nat.le_refl _) _).trans e
  have eq := (o.rootList g e).trans u
  refine ⟨rs,eq,?_⟩
  have ord := bhRootsOrdered M (h+1) p s
  rw [eq] at ord
  rw [initial,excluded,if_neg (show ¬small M (h+1) p s s from matIrrefl)]
  apply scan_eq ord
  intro r m
  have t : Tmp M (h+1) p s r := bhRootsMem.mp (by rw [eq];exact List.mem_cons_of_mem _ m)
  rw [fails,← number_strict 0,o.trial g e t,o.trial g e (ordinaryRoot d).1]
  exact Iff.rfl

#print axioms Indexed.pick
end BHM
