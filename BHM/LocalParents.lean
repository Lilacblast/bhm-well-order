import BHM.AfterGate

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

theorem indexInj {x y : Option Nat} (e : indexOf x = indexOf y) : x = y := by
  cases x <;> cases y <;> simp [indexOf] at *;assumption

theorem ptrInPast (t : a ∈ past M (j+1) b) : a < ptr M j b := by
  cases e : dad M j b with
  | none => rw [nonePast.mp e] at t;contradiction
  | some x => simpa [ptr,e,indexOf] using Nat.lt_succ_of_le (dadLast e t)

theorem ptrOfLower (a : past M j x = past M j y) (b : M j x ≤ M j y) :
    ptr M j x ≤ ptr M j y := by
  cases e : dad M j x with
  | none => simp [ptr,e,indexOf]
  | some v =>
    have p := pastMem.mpr (dadPath e)
    have m : v ∈ past M (j+1) y := by
      rw [pastNext,a,List.mem_filter,decide_eq_true_eq] at p
      rw [pastNext,List.mem_filter,decide_eq_true_eq]
      exact ⟨p.1,Nat.lt_of_lt_of_le p.2 b⟩
    exact (show ptr M j x = v+1 by simp [ptr,e,indexOf]) ▸
      (show v+1 ≤ ptr M j y from ptrInPast m)

theorem ptrDigit (g : Solid M x) (t : Solid M y) (e : ptr M j x = ptr M j y) :
    M j x = M j y := by
  rw [g.canon j _ (Nat.le_refl _),t.canon j _ (Nat.le_refl _),indexInj e]

theorem ptrOfPair (a : ChainPair M h q x) (l : h ≤ j) : ptr M j x ≤ q := by
  cases e : dad M j x with
  | none => simp [ptr,e,indexOf]
  | some v =>
    have t : v ∈ past M (h+1) x := pastMem.mpr
      ⟨priorRows (dadPath e).1 (by omega), (dadPath e).2⟩
    rw [← sharedPast a.2] at t
    simpa [ptr,e,indexOf] using (show v+1 ≤ q from (pastMem.mp t).2)

theorem ptrExternal (b : q ∈ path M j x) (v : ptr M j x ≤ q) :
    ptr M j x ≤ ptr M j q := by
  cases e : dad M j x with
  | none => simp [ptr,e,indexOf]
  | some a =>
    have l : a < q := by
      simp [ptr,e,indexOf] at v
      exact v
    have t := retainedAlong (dadPath e).1 b (Nat.le_of_lt l)
    simpa [ptr,e,indexOf] using (show a+1 ≤ ptr M j q from ptrInPast (pastMem.mpr ⟨t,l⟩))

variable {level : Nat}

theorem traceExternal (p : 0 < i) (e : ptr M j (q+i) ≤ q) :
    trace M level q j i = star (ptr M j (q+i)) := by simp [trace,edge,e,Nat.ne_of_gt p]

theorem traceInternal (p : 0 < i) :
    trace M level q j i = num k ↔ dad M j (q+i) = some (q+k) := by
  rw [← indexSome]
  simp only [trace,Nat.ne_of_gt p,false_and,if_false,edge,ptr]
  split <;> simp <;> omega

theorem throughPath (p : 0 < n)
    (eq : ∀ a, 0 < a → a ≤ n → trace M level q j a = trace N level u j a)
    (a : q+i ∈ path M (j+1) (q+n)) : u+i ∈ path N (j+1) (u+n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_or_eq_of_le (pathLimit a) with l|l
    · have earlier := pastMem.mpr ⟨a,l⟩
      cases e : dad M j (q+n) with
      | none => rw [nonePast.mp e] at earlier;contradiction
      | some v =>
        have b := dadLast e earlier
        have c := (dadPath e).2
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q ≤ v)
        have t := (traceInternal (level:=level) p).mpr e
        rw [eq n p (Nat.le_refl _)] at t
        have d := (traceInternal p).mp t
        have l' : u+i < u+n := by omega
        apply (pastMem.mp _).1
        rw [atDad d]
        by_cases z : k = 0
        · rw [show i = k by omega];exact memLast _ _ _
        rw [atDad e] at earlier
        exact ih k (by omega) (by omega) (fun m v a => eq m v (by omega)) earlier
    rw [show i = n by omega];exact memLast _ _ _

theorem segmentPath (eq : EarlierCode (trace M level q) (trace N level u) n h) (le : j ≤ h)
    (a : q+i ∈ path M j (q+n)) : u+i ∈ path N j (u+n) := by
  cases j with
  | zero =>
    have bound := pathLimit a
    exact List.mem_range.mpr (by omega)
  | succ j =>
    by_cases z : n = 0
    · have bound := pathLimit a
      rw [show i = n by omega];exact memLast _ _ _
    exact throughPath (by omega) (fun a _ v => eq.cell (by unfold BeforeCell;omega)) a

#print axioms ptrOfLower
#print axioms segmentPath
end IHMS2.Copies
