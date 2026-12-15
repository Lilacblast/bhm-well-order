import BHM.ActualLevels

namespace IHMS2.Marked
open Copies Spine Field Letter Link

variable {E : Layout} {T U : Sheet} {x y z r s h i j v k w t n m a b p : Nat}

/-- Positions before w are immaterial to observations rooted at or after w. -/
def AgreeFrom (w : Nat) (T U : Sheet) := ∀ j z, w ≤ z → T j z = U j z

namespace AgreeFrom
variable (f : AgreeFrom w T U)
include f

theorem keyEq (l : w ≤ x) : keys T k x = keys U k x := by
  unfold keys;rw [f _ _ l]

theorem mem (l : w ≤ x) : x ∈ path (keys T) k z ↔ x ∈ path (keys U) k z := by
  induction k generalizing x with
  | zero => exact Iff.rfl
  | succ k ih =>
    rcases Nat.lt_trichotomy x z with t|rfl|t
    · rw [gateIff (l:=t),gateIff (l:=t),f.keyEq l,f.keyEq (Nat.le_trans l (Nat.le_of_lt t))]
      unfold gate
      rw [ih l,f.keyEq l]
      constructor
      · rintro ⟨⟨s,g⟩,u⟩
        refine ⟨⟨s,?_⟩,u⟩
        intro v e p q
        have a := Nat.le_trans l (Nat.le_of_lt p)
        rw [← f.keyEq a];exact g _ ((ih a).mpr e) p q
      rintro ⟨⟨s,g⟩,u⟩
      refine ⟨⟨s,?_⟩,u⟩
      intro v e p q
      have a := Nat.le_trans l (Nat.le_of_lt p)
      rw [f.keyEq a];exact g _ ((ih a).mp e) p q
    · exact iff_of_true (memLast ..) (memLast ..)
    exact iff_of_false (fun e => Nat.not_lt_of_le (pathLimit e) t)
      (fun e => Nat.not_lt_of_le (pathLimit e) t)

theorem crosses (l : w ≤ x) : gate (keys T) k x z ↔ gate (keys U) k x z := by
  unfold gate;rw [f.mem l,f.keyEq l]
  apply and_congr_right;intro _
  constructor
  · intro v i e p q
    have a := Nat.le_trans l (Nat.le_of_lt p)
    rw [← f.keyEq a];exact v _ ((f.mem a).mpr e) p q
  intro v i e p q
  have a := Nat.le_trans l (Nat.le_of_lt p)
  rw [f.keyEq a];exact v _ ((f.mem a).mp e) p q

theorem blocks (l : w ≤ x) (k) : code T k x = code U k x := by
  funext j i
  have eq := f.crosses (k:=j) (z:=x+i) l
  simp only [code,f _ _ l,f _ (x+i) (by omega)]
  split
  · split
    · rfl
    split
    · next c => rw [if_pos (eq.mp c)]
    next c => rw [if_neg (fun t => c (eq.mpr t))]
  rfl

theorem supports (E) (l : w ≤ x) (k) : support E T k x = support E U k x := by
  funext z;apply propext
  unfold support;rw [f.mem l,regularSame (U:=T) (T:=U) (fun j _ => f j _ l)]

theorem mask (a : Mask Nat) : AgreeFrom w (unveil T a) (unveil U a) := by
  intro j z l;simp only [unveil,f _ z l]

theorem unchanged (E i) : Unchanged E.m i (tree E T) (tree E U) w := by
  have lo : ∀ x, On (tree E T) w i x → w ≤ x :=
    fun _ d => pathLimit (onTree.mp d).2.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · funext y;apply propext;rw [onTree,onTree,f.supports E (Nat.le_refl w)]
  · intro a _ x p;funext j;exact f.mask a j _ (lo _ p)
  · intro a _ x p k _ _;exact (f.mask a).supports _ (lo _ p) _
  · intro a _ x p k _ _ _
    simp only [tree,Link.short,view,(f.mask a).blocks (lo _ p)]
  intro a _ x p k _ _ y b
  have ly := Nat.le_trans (lo _ p) (pathLimit b.2.1)
  simp only [Same,tree,view,(f.mask a).blocks (lo _ p),(f.mask a).blocks ly,iff_self,and_self]

theorem fits {B : Context Nat} (q : Fits E.m i b (env E U a) B w) :
    Fits E.m i b (env E T a) B w := by
  have d := f.unchanged E i
  exact ⟨q.1,q.2.1,fun _ z => q.2.2.1 _ (d.zone ▸ z),d.pull q.2.2.2⟩
end AgreeFrom

theorem afterRoot (l : r < w) : AgreeFrom w T (unveil T (spot r h)) := by
  intro j z t;simp [unveil,spot,show r ≠ z by omega]

#print axioms AgreeFrom.unchanged
#print axioms AgreeFrom.fits
end IHMS2.Marked
