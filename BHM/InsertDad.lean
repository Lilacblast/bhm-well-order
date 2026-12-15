import BHM.InsertPaths

namespace IHMS2.Copies
open Columns Spine

variable {M N : Rows} {r d h j x y z u : Nat}

theorem dadLast (e : dad M j y = some x) (m : z ∈ past M (j+1) y) : z ≤ x := by
  rw [atDad e] at m;exact pathLimit m

theorem nonePast : dad M j y = none ↔ past M (j+1) y = [] :=
  List.getLast?_eq_none_iff

theorem dadFrom (m : x ∈ past M (j+1) y)
    (b : ∀ z ∈ past M (j+1) y, z ≤ x) : dad M j y = some x := by
  cases e : dad M j y with
  | none => rw [nonePast.mp e] at m;contradiction
  | some z => exact congrArg some (Nat.le_antisymm (b z (pastMem.mpr (dadPath e))) (dadLast e m))

def jump (r d x : Nat) := if x < r then x else x+d

theorem jumpStrict (r d : Nat) (l : x < y) : jump r d x < jump r d y := by
  unfold jump;split <;> split <;> omega

theorem jumpInj (e : jump r d x = jump r d y) : x = y := by
  rcases Nat.lt_trichotomy x y with t|t|t
  · exact False.elim (Nat.ne_of_lt (jumpStrict _ _ t) e)
  · exact t
  exact False.elim (Nat.ne_of_lt (jumpStrict _ _ t) e.symm)

theorem optJumpInj {a b : Option Nat} (e : a.map (jump r d) = b.map (jump r d)) : a = b := by
  cases a <;> cases b <;> simp_all
  exact jumpInj e

namespace Insert
variable (a : Insert M N r d h)
include a

theorem pathJump (b : r ≤ y) (j x) :
    jump r d x ∈ path N j (y+d) ↔ x ∈ path M j y := by
  rw [jump];split
  next l => exact a.outside b l j
  next l => exact a.inner (Nat.le_of_not_lt l) j

theorem pastJump (b : r ≤ y) (j x) :
    jump r d x ∈ past N j (y+d) ↔ x ∈ past M j y := by
  rw [pastMem,pastMem,a.pathJump b]
  apply and_congr_right;intro _
  unfold jump;split <;> omega

theorem father (b : r < y) (j : Nat) :
    dad N j (y+d) = (dad M j y).map (jump r d) := by
  have bound (x) (m : x ∈ past N (j+1) (y+d)) :
      ∃ u ∈ past M (j+1) y, x ≤ jump r d u := by
    obtain ⟨p,l⟩ := pastMem.mp m
    rcases Nat.lt_or_ge x r with t|t
    · exact ⟨x,pastMem.mpr ⟨(a.outside (Nat.le_of_lt b) t _).mp p,by omega⟩,
        by simp [jump,t]⟩
    rcases Nat.lt_or_ge x (r+d) with z|z
    · have v := (a.middle (Nat.le_of_lt b) t z _).mp p
      exact ⟨r,pastMem.mpr ⟨v.2.2,b⟩,by simp [jump];omega⟩
    rw [show x = x-d+d by omega] at p
    have q : r ≤ x-d := by omega
    exact ⟨x-d,pastMem.mpr ⟨(a.inner q _).mp p,by omega⟩,
      by simp [jump,Nat.not_lt_of_ge q];omega⟩
  cases e : dad M j y with
  | none =>
    apply nonePast.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m
    obtain ⟨u,z,_⟩ := bound _ m
    rw [nonePast.mp e] at z;contradiction
  | some z =>
    apply dadFrom ((a.pastJump (Nat.le_of_lt b) j.succ z).mpr (pastMem.mpr (dadPath e)))
    intro x m
    obtain ⟨u,q,l⟩ := bound _ m
    rcases Nat.lt_or_eq_of_le (dadLast e q) with t|t
    · exact Nat.le_trans l (Nat.le_of_lt (jumpStrict _ _ t))
    rw [← t];exact l

theorem liftCanon (l : r < y) (g : Canonical M j y) :
    N j (y+d) = (dad N j (y+d)).elim 0 (fun z => N j z + 1) := by
  have old := g y (Nat.le_refl _)
  have b := Nat.le_of_lt l
  rw [a.father l]
  cases e : dad M j y with
  | none =>
    have no : r ∉ path M (j+1) y := by
      intro m
      have q := pastMem.mpr ⟨m,l⟩
      rw [nonePast.mp e] at q;contradiction
    rw [a.off b no]
    rw [e] at old;exact old
  | some z =>
    rw [e] at old
    change M j y = M j z + 1 at old
    change N j (y+d) = N j (jump r d z) + 1
    rw [a.write j y b,jump]
    have link : r ∈ path M (j+1) y ↔ r ∈ path M (j+1) z := by
      rw [← atDad e,pastMem,and_iff_left l]
    simp only [link]
    by_cases low : z < r
    · rw [if_pos low]
      have no : r ∉ path M (j+1) z := fun m => Nat.not_le_of_gt low (pathLimit m)
      simp [no,← a.pre _ low,old]
    rw [if_neg low,a.write j z (by omega)]
    omega

#print axioms father
#print axioms liftCanon
theorem highDad (t : h ≤ j) : dad N j (r+d) = dad M j r := by
  have e (x : Nat) : x ∈ past N (j+1) (r+d) ↔ x ∈ past M (j+1) r := by
    rcases Nat.lt_or_ge x r with xr|xr
    · rw [pastMem,pastMem,a.outside (Nat.le_refl _) xr]
      exact and_congr_right (fun _ => by omega)
    have z : x ∉ past M (j+1) r := fun m => Nat.not_lt_of_ge xr (pastMem.mp m).2
    refine iff_of_false (fun m => ?_) z
    obtain ⟨n,b⟩ := pastMem.mp m
    have := ((a.middle (Nat.le_refl r) xr b (j+1)).mp n).1
    omega
  cases u : dad M j r with
  | none =>
    apply nonePast.mpr;apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m
    have v := (e x).mp m
    rw [nonePast.mp u] at v;contradiction
  | some z =>
    exact dadFrom ((e z).mpr (pastMem.mpr (dadPath u))) fun x m => dadLast u ((e x).mp m)

theorem upperCanon (t : h ≤ j) (g : Canonical M j r) :
    N j (r+d) = (dad N j (r+d)).elim 0 (fun z => N j z+1) := by
  rw [a.highDad t,a.top (Nat.le_refl _) t,g _ (Nat.le_refl _)]
  cases e : dad M j r with
  | none => rfl
  | some z => simp [a.pre _ (dadPath e).2]

theorem extend (head : Solid N (r+d)) (old : Solid M x) : Solid N (x+d) := by
  constructor
  intro j v l
  rcases (Nat.lt_or_ge (r+d) v).symm with t|t
  · exact head.canon j v t
  have va : v-d+d = v := by omega
  have q := a.liftCanon (y:=v-d) (by omega) ((old.shorter (by omega : v-d ≤ x)).canon j)
  rwa [va] at q

end Insert
end IHMS2.Copies
