import IHMS2.SecondColumn
import IHMS2.CopySupport

/- Exact indices for weak and strict coverage by finite blocks.
The target may have a continuation past its P0 subtree. -/
namespace IHMS2.Copies

open Columns

def cols (R : Rows) (start n : Nat) : Matrix :=
  (List.range n).map (fun i j => R j (start+i))

theorem stepCols (R : Rows) (k n : Nat) :
    cols R k (n+1) = (fun j => R j k) :: cols R (k+1) n := by
  unfold cols
  have eq : List.range (n+1) = [0] ++ (List.range n).map (fun i => 1+i) := by
    rw [Nat.add_comm n 1,List.range_add]
    rfl
  rw [eq]
  simp [Function.comp_def,Nat.add_assoc]

theorem matIrrefl {M : Matrix} (h : MatLT M M) : False := by
  induction M with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | first l => exact colIrrefl l
    | rest l => exact ih l

theorem colAsym {x y} (a : ColLT x y) (b : ColLT y x) : False := by
  obtain ⟨j,h,l⟩ := a
  obtain ⟨k,m,g⟩ := b
  rcases Nat.lt_trichotomy j k with d|d|d
  · exact Nat.ne_of_gt l (m j d)
  · subst j; exact Nat.lt_asymm l g
  exact Nat.ne_of_gt g (h k d)

theorem matAsym {M N : Matrix} (l : MatLT M N) (r : MatLT N M) : False := by
  induction l with
  | shorter => cases r
  | first c =>
    cases r with
    | first d => exact colAsym c d
    | rest => exact colIrrefl c
  | rest l ih =>
    cases r with
    | first c => exact colIrrefl c
    | rest d => exact ih d

theorem sameHead {M N} {x : Col} : MatLT (x::M) (x::N) ↔ MatLT M N := by
  constructor
  · intro e
    cases e with
    | first l => exact False.elim (colIrrefl l)
    | rest l => exact l
  exact .rest

theorem samePre (p : Matrix) {M N} : MatLT (p ++ M) (p ++ N) ↔ MatLT M N := by
  induction p with
  | nil => exact Iff.rfl
  | cons _ _ ih => exact sameHead.trans ih

theorem firstAt {M N : Rows} {i j} (e : First M N i j)
    {a b} (left : i < a) (right : i < b) :
    MatLT (cols M 0 a) (cols N 0 b) := by
  suffices ∀ k d, k+d = i → ∀ x y, d < x → d < y →
      MatLT (cols M k x) (cols N k y) from this 0 i (by omega) _ _ left right
  intro k d
  induction d generalizing k with
  | zero =>
    rintro h (_|x) (_|y) p q <;> try omega
    rw [stepCols,stepCols,show k = i by omega]
    exact .first ⟨_,e.2⟩
  | succ d ih =>
    rintro h (_|x) (_|y) p q <;> try omega
    have eq : (fun j => M j k) = (fun j => N j k) := funext (e.1 k (by omega))
    rw [stepCols,stepCols,eq]
    exact .rest (ih (k+1) (by omega) x y (by omega) (by omega))

theorem prefixLen {M N : Rows} {a b} (l : a < b) (eq : SameUntil M N a) :
    MatLT (cols M 0 a) (cols N 0 b) := by
  suffices ∀ k d, k+d = a → ∀ e, d < e → MatLT (cols M k d) (cols N k e)
      from this 0 a (by omega) b l
  intro k d
  induction d generalizing k with
  | zero =>
    rintro _ (_|e) p
    · omega
    rw [stepCols]
    exact .shorter
  | succ d ih =>
    rintro h (_|e) p
    · omega
    have q : (fun j => M j k) = (fun j => N j k) := funext (eq k (by omega))
    rw [stepCols,stepCols,q]
    exact .rest (ih (k+1) (by omega) e (by omega))

theorem equalLen {M N : Rows} {a} (eq : SameUntil M N a) :
    cols M 0 a = cols N 0 a := by
  unfold cols
  apply List.map_congr_left
  intro i m
  simp only [Nat.zero_add]
  exact funext (eq i (List.mem_range.mp m))

#print axioms firstAt
#print axioms prefixLen

def target (P : Matrix) (R : Rows) (t n : Nat) := P ++ cols (drop R t) 0 n

def expanded (P : Matrix) (R : Rows) (t h k : Nat) :=
  P ++ cols (drop (word R t h) t) 0 (k*t)

def Covers (P : Matrix) (R : Rows) (t h n k : Nat) :=
  ¬ MatLT (expanded P R t h k) (target P R t n)

def Exceeds (P : Matrix) (R : Rows) (t h n k : Nat) :=
  MatLT (target P R t n) (expanded P R t h k)

variable {P : Matrix} {R : Rows} {t h n i j a k : Nat}

theorem noIndex (nz : t ≠ 0) (src : Earlier R t h)
    (diff : First (rebase R t h R) (drop R t) i j)
    (short : i < n) : ¬ Covers P R t h n k := by
  intro co
  apply co
  apply (samePre P).mpr
  have d := negative nz src diff
  by_cases a : i < k*t
  · exact firstAt d a short
  exact prefixLen (by omega) (fun z l => d.1 z (by omega))

theorem indexBound (nz : t ≠ 0) :
    i < k*t ↔ i/t+1 ≤ k := by
  exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero nz)).symm

theorem threshold (nz : t ≠ 0) (d : First (drop R t) (drop (word R t h) t) i j)
    (short : i < n) :
    (Covers P R t h n k ↔ i/t+1 ≤ k) ∧ (Exceeds P R t h n k ↔ i/t+1 ≤ k) := by
  rw [← indexBound nz]
  have co : Covers P R t h n k → i < k*t := by
    intro c
    apply Nat.lt_of_not_ge
    intro le
    exact c ((samePre P).mpr
      (prefixLen (Nat.lt_of_le_of_lt le short)
        (fun z l b => (d.1 z (Nat.lt_of_lt_of_le l le) b).symm)))
  have ex : i < k*t → Exceeds P R t h n k := fun l =>
    (samePre P).mpr (firstAt d short l)
  exact ⟨⟨co,fun l => matAsym (ex l)⟩,⟨fun l => co (matAsym l),ex⟩⟩

theorem atDiff (nz : t ≠ 0) (src : Earlier R t h)
    (diff : First (drop R t) (rebase R t h R) i j)
    (short : i < n) :
    (Covers P R t h n k ↔ i/t+1 ≤ k) ∧ (Exceeds P R t h n k ↔ i/t+1 ≤ k) :=
  threshold nz (positive nz src diff) short

theorem atExit (nz : t ≠ 0) (src : Earlier R t h) (active : 0 < h)
    (part : 0 < a) (exit : R 0 (t+a) ≤ R 0 t)
    (same : SameUntil (rebase R t h R) (drop R t) a) (short : a < n) :
    (Covers P R t h n k ↔ a/t+1 ≤ k) ∧ (Exceeds P R t h n k ↔ a/t+1 ≤ k) :=
  threshold nz (endPositive nz src active part exit same) short

theorem whole (nz : t ≠ 0) (src : Earlier R t h) (pos : 0 < n)
    (same : SameUntil (rebase R t h R) (drop R t) n) :
    (Covers P R t h n k ↔ (n-1)/t+1 ≤ k) ∧ (Exceeds P R t h n k ↔ n/t+1 ≤ k) := by
  have eq := matchedTarget nz src same
  rw [← indexBound nz,← indexBound nz]
  rcases Nat.lt_trichotomy (k*t) n with lt|e|gt
  · have d : MatLT (expanded P R t h k) (target P R t n) :=
      (samePre P).mpr (prefixLen lt (fun z l => eq z (Nat.lt_trans l lt)))
    exact ⟨⟨fun c => False.elim (c d),by intro; omega⟩,
      ⟨fun b => False.elim (matAsym d b),by intro; omega⟩⟩
  · have z : expanded P R t h k = target P R t n := by
      unfold expanded target
      rw [e,equalLen eq]
    have c : Covers P R t h n k := by unfold Covers; rw [z]; exact matIrrefl
    have b : ¬ Exceeds P R t h n k := by unfold Exceeds; rw [z]; exact matIrrefl
    exact ⟨⟨fun _ => by omega,fun _ => c⟩,⟨fun h => False.elim (b h),by intro; omega⟩⟩
  have d : Exceeds P R t h n k := (samePre P).mpr
    (prefixLen gt (fun z l b => (eq z l b).symm))
  exact ⟨⟨fun _ => by omega,fun _ => matAsym d⟩,⟨fun _ => gt,fun _ => d⟩⟩

#print axioms noIndex
#print axioms atDiff
#print axioms atExit
#print axioms whole

theorem colSplit {M N : Rows} {i} (diff : ¬ ∀ j, M j i = N j i) :
    ∃ j, (∀ a, a < j → M a i = N a i) ∧ (M j i < N j i ∨ N j i < M j i) := by
  classical
  have ex : ∃ j, M j i ≠ N j i := Classical.byContradiction (by
    intro no
    apply diff
    exact fun j => Classical.byContradiction (fun h => no ⟨j,h⟩))
  obtain ⟨j,h⟩ := ex
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases ok : ∀ a, a < j → M a i = N a i
    · exact ⟨j,ok,Nat.lt_or_gt_of_ne h⟩
    apply Classical.byContradiction
    intro no
    apply ok
    intro a l
    exact Classical.byContradiction (fun d => no (ih a l d))

theorem splitWords (M N : Rows) (n : Nat) :
    SameUntil M N n ∨ ∃ i, i < n ∧ ∃ j, First M N i j ∨ First N M i j := by
  induction n with
  | zero => exact Or.inl (fun _ l => False.elim (Nat.not_lt_zero _ l))
  | succ n ih =>
    rcases ih with pre|⟨i,l,q⟩
    · by_cases eq : ∀ j, M j n = N j n
      · left
        intro i b
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with e|l
        · subst i; exact eq
        exact pre i l
      obtain ⟨j,m,h⟩ := colSplit eq
      right
      refine ⟨n,Nat.lt_succ_self n,j,?_⟩
      rcases h with e|e
      · exact Or.inl ⟨pre,m,e⟩
      exact Or.inr ⟨fun v l a => (pre v l a).symm,fun v l => (m v l).symm,e⟩
    exact Or.inr ⟨_,Nat.lt_succ_of_lt l,q⟩

/-- The original rebased cone starts before the target. Compare the
first n columns, where n counts all remaining columns, including the
continuation beyond the target subtree. -/
theorem classify (P : Matrix) (nz : t ≠ 0) (src : Earlier R t h) (pos : 0 < n) :
    (SameUntil (rebase R t h R) (drop R t) n ∧
      ∀ k, (Covers P R t h n k ↔ (n-1)/t+1 ≤ k) ∧ (Exceeds P R t h n k ↔ n/t+1 ≤ k)) ∨
    (∃ i j, i < n ∧ First (rebase R t h R) (drop R t) i j ∧
      ∀ k, ¬ Covers P R t h n k) ∨
    (∃ i j, i < n ∧ First (drop R t) (rebase R t h R) i j ∧
      ∀ k, (Covers P R t h n k ↔ i/t+1 ≤ k) ∧ (Exceeds P R t h n k ↔ i/t+1 ≤ k)) := by
  rcases splitWords (rebase R t h R) (drop R t) n with s|⟨i,l,j,e|e⟩
  · exact Or.inl ⟨s,fun _ => whole nz src pos s⟩
  · exact Or.inr (Or.inl ⟨i,j,l,e,fun _ => noIndex nz src e l⟩)
  exact Or.inr (Or.inr ⟨i,j,l,e,fun _ => atDiff nz src e l⟩)

#print axioms classify

theorem boundedTest (P : Matrix) (nz : t ≠ 0) (src : Earlier R t h) (pos : 0 < n) :
    ((∃ k, Covers P R t h n k) ↔ Covers P R t h n ((n-1)/t+1)) ∧
    ((∃ k, Covers P R t h n k) ↔ Exceeds P R t h n (n/t+1)) := by
  rcases classify P nz src pos with ⟨_,m⟩|⟨_,_,_,_,neg⟩|⟨i,_,l,_,m⟩
  · have a := (m _).1.mpr (Nat.le_refl _)
    have b := (m _).2.mpr (Nat.le_refl _)
    exact ⟨⟨fun _ => a,fun _ => ⟨_,a⟩⟩,⟨fun _ => b,fun _ => ⟨_,a⟩⟩⟩
  · have no (x : ∃ k, Covers P R t h n k) : False := by
      obtain ⟨k,v⟩ := x
      exact neg k v
    exact ⟨⟨fun v => False.elim (no v),fun q => ⟨_,q⟩⟩,
      ⟨fun v => False.elim (no v),fun q => ⟨_,matAsym q⟩⟩⟩
  have a := (m ((n-1)/t+1)).1.mpr (Nat.succ_le_succ (Nat.div_le_div_right (by omega)))
  have b := (m (n/t+1)).2.mpr (Nat.succ_le_succ (Nat.div_le_div_right (Nat.le_of_lt l)))
  exact ⟨⟨fun _ => a,fun _ => ⟨_,a⟩⟩,⟨fun _ => b,fun _ => ⟨_,a⟩⟩⟩

/-- a is the length of the whole target subtree, b is the length
of its ancestor subtree, and n includes all later siblings. -/
theorem coneTest {b} (P : Matrix) (nz : t ≠ 0) (src : Earlier R t h)
    (ph : 0 < h) (pos : 0 < a) (lt : a < b) (total : a ≤ n)
    (exit : a < n → R 0 (t+a) ≤ R 0 t) :
    (∃ k, Covers P R t h n k) ↔
      MatLT (cols (drop R t) 0 a) (cols (rebase R t h R) 0 b) := by
  rcases splitWords (rebase R t h R) (drop R t) a with same|⟨i,l,j,d|d⟩
  · have m : MatLT (cols (drop R t) 0 a) (cols (rebase R t h R) 0 b) :=
      prefixLen lt (fun v p r => (same v p r).symm)
    refine ⟨fun _ => m,fun _ => ?_⟩
    rcases Nat.eq_or_lt_of_le total with rfl|short
    · exact ⟨_,(whole nz src pos same).1.mpr (Nat.le_refl _)⟩
    exact ⟨_,(atExit nz src ph pos (exit short) same short).1.mpr (Nat.le_refl _)⟩
  · have u := Nat.lt_of_lt_of_le l total
    constructor
    · rintro ⟨k,c⟩
      exact False.elim (noIndex nz src d u c)
    intro m
    exact False.elim (matAsym m (firstAt d (Nat.lt_trans l lt) l))
  exact ⟨fun _ => firstAt d l (Nat.lt_trans l lt),
    fun _ => ⟨_,(atDiff nz src d (Nat.lt_of_lt_of_le l total)).1.mpr (Nat.le_refl _)⟩⟩

#print axioms boundedTest
#print axioms coneTest

end IHMS2.Copies
