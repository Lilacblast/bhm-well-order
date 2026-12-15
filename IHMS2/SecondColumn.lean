import IHMS2.LayerInduction

/- The row bound is a direct prefix invariant of the actual copying
formula. Entries past the finite end of a column are zero. -/
namespace IHMS2.Columns

abbrev Col := Nat → Nat
abbrev Matrix := List Col

def zero : Col := fun _ => 0
def ones (n : Nat) : Col := fun j => if j < n then 1 else 0

def Below (n : Nat) (M : Matrix) := ∀ x ∈ M, ∀ j, n ≤ j → x j = 0

def Start (n : Nat) : Matrix → Prop
  | [] => n = 0
  | [x] => x = zero ∧ n = 0
  | x::y::_ => x = zero ∧ y = ones n

def Shape (n : Nat) (M : Matrix) := Start n M ∧ Below n M

def Active (h : Nat) (last : Col) :=
  0 < last h ∧ ∀ j, h < j → last j = 0

/-- Relative to the physical copy root, the first copy changes exactly
the lower rows. Later columns have arbitrary support flags below h. -/
def rootCopy (h : Nat) (last root : Col) : Col :=
  fun j => if j < h then last j else root j

def copyCol (h : Nat) (last root : Col) (k : Nat) (flags : Col) (old : Col) : Col :=
  fun j => old j + k * (if j < h then last j - root j else 0) * flags j

def copies (h : Nat) (last root : Col) (B L : Matrix) :=
  ∀ x ∈ L, ∃ old ∈ B, ∃ k flags, x = copyCol h last root k flags old

/-- Overapproximation of nonempty-index steps. The order and number of
copies after the first inserted column need not be constrained. -/
inductive Step : Matrix → Matrix → Prop where
  | drop (pre : Matrix) (last : Col) : Step (pre ++ [last]) pre
  | copy (pre : Matrix) (root : Col) (block : Matrix) (last : Col)
      (h : Nat) (tail : Matrix) (act : Active h last)
      (rest : copies h last root (root::block) tail) :
      Step ((pre ++ root::block) ++ [last])
        ((pre ++ root::block) ++ rootCopy h last root :: tail)
  | same (M : Matrix) : Step M M

inductive Finite : Matrix → Prop where
  | apex (n : Nat) : Finite [zero, ones (n+1)]
  | move {M N} : Finite M → Step M N → Finite N

theorem zeroBelow (n) : Below n [zero] := by
  intro x m j _
  simp only [List.mem_singleton] at m
  rw [m]; rfl

theorem apexShape (n) : Shape n [zero,ones n] := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  intro x m j le
  rcases List.mem_cons.mp m with eq|e
  · subst x; rfl
  have eq := List.mem_singleton.mp e
  subst x
  simp [ones,Nat.not_lt_of_le le]

theorem activeLow {n h M last} (b : Below n (M ++ [last])) (a : Active h last) :
    h < n := by
  apply Nat.lt_of_not_ge
  intro ge
  have eq := b last (by simp) h ge
  exact (Nat.ne_of_gt a.1) eq

theorem copiedBelow {M R tail : Matrix} {n h last root}
    (b : Below n M) (br : Below n R) (inM : root ∈ M) (hn : h ≤ n)
    (c : copies h last root R tail) :
    Below n (M ++ rootCopy h last root :: tail) := by
  intro x m i hi
  rcases List.mem_append.mp m with mem|mem
  · exact b x mem i hi
  have off : ¬ i < h := Nat.not_lt_of_le (Nat.le_trans hn hi)
  rcases List.mem_cons.mp mem with eq|m'
  · subst x; simp [rootCopy,off,b _ inM i hi]
  obtain ⟨y,my,k,flags,rfl⟩ := c _ m'
  simp [copyCol,off,br y my i hi]

theorem shortShape {root : Col} {tail n h last}
    (shape : Shape n [root,last]) (a : Active h last) (c : copies h last root [root] tail) :
    Shape h ([root] ++ rootCopy h last root :: tail) := by
  have x : root = zero := shape.1.1
  have y : last = ones n := shape.1.2
  have hn : h < n := activeLow (M:=[root]) shape.2 a
  subst root last
  refine ⟨⟨rfl,?_⟩,copiedBelow (zeroBelow _) (zeroBelow _) List.mem_cons_self
    (Nat.le_refl _) c⟩
  funext j
  by_cases l : j < h
  · simp [rootCopy,ones,l,Nat.lt_trans l hn]
  simp [rootCopy,ones,l,zero]

#print axioms shortShape

theorem startPrefix {n} {P L R : Matrix} (len : 2 ≤ P.length)
    (h : Start n (P ++ L)) : Start n (P ++ R) := by
  match P with
  | [] => contradiction
  | [_] => contradiction
  | _::_::_ => exact h

theorem stepShape {M N n} (shape : Shape n M) (step : Step M N) :
    ∃ k, Shape k N := by
  cases step with
  | same => exact ⟨_,shape⟩
  | drop =>
    match N with
    | [] => exact ⟨0,rfl,by simp [Below]⟩
    | [x] =>
      have e : x = zero := shape.1.1
      subst x
      exact ⟨0,⟨rfl,rfl⟩,zeroBelow _⟩
    | x::y::p =>
      exact ⟨n,shape.1,fun v m => shape.2 _ (List.mem_append_left _ m)⟩
  | copy pre root block last h tail act rest =>
    let M := pre ++ root::block
    have b : Below n M := fun v m => shape.2 _ (List.mem_append_left _ m)
    have r : Below n (root::block) := fun v m => b _ (List.mem_append_right _ m)
    have nr : root ∈ M := List.mem_append_right _ List.mem_cons_self
    have l : h < n := activeLow (M:=M) shape.2 act
    by_cases long : 2 ≤ M.length
    · exact ⟨n,startPrefix long shape.1,copiedBelow b r nr (Nat.le_of_lt l) rest⟩
    have ep : pre = [] := by
      simp only [M,List.length_append,List.length_cons] at long
      exact List.length_eq_zero_iff.mp (by omega)
    have eb : block = [] := by
      simp only [M,List.length_append,List.length_cons] at long
      exact List.length_eq_zero_iff.mp (by omega)
    subst pre block
    exact ⟨_,shortShape shape act rest⟩

theorem shapeOf {M} (m : Finite M) : ∃ n, Shape n M := by
  induction m with
  | apex n => exact ⟨_,apexShape _⟩
  | move _ s ih =>
    obtain ⟨n,b⟩ := ih
    exact stepShape b s

def ColLT (a b : Col) := ∃ j, (∀ i, i < j → a i = b i) ∧ a j < b j

inductive MatLT : Matrix → Matrix → Prop where
  | shorter {x xs} : MatLT [] (x::xs)
  | first {x y xs ys} : ColLT x y → MatLT (x::xs) (y::ys)
  | rest {x xs ys} : MatLT xs ys → MatLT (x::xs) (x::ys)

theorem colIrrefl {x} (lt : ColLT x x) : False := by
  obtain ⟨_,_,l⟩ := lt
  exact Nat.lt_irrefl _ l

theorem onesBound {m n} (lt : ColLT (ones m) (ones n)) : m < n := by
  obtain ⟨i,_,l⟩ := lt
  unfold ones at l
  split at l <;> split at l <;> omega

theorem prefixLength {m n} (eq : ones m = ones n) : m = n := by
  have e := congrFun eq m
  have d := congrFun eq n
  rcases Nat.lt_trichotomy m n with l|l|l
  · simp [ones,l] at e
  · exact l
  simp [ones,l] at d

theorem heightBound {M N m n} (left : Shape m M) (right : Shape n N)
    (lt : MatLT M N) : m ≤ n := by
  match M with
  | [] => rw [show m = 0 from left.1]; exact Nat.zero_le _
  | [_] => rw [show m = 0 from left.1.2]; exact Nat.zero_le _
  | x::y::xs =>
    cases lt with
    | @first _ z _ zs c =>
      have ex : x = zero := left.1.1
      have ez : z = zero := by cases zs <;> exact right.1.1
      rw [ex,ez] at c
      exact False.elim (colIrrefl c)
    | rest l =>
      have ey : y = ones m := left.1.2
      cases l with
      | first q =>
        have le : ∀ z, ∀ zs, Shape n (x::z::zs) → z = ones n := fun _ _ s => s.1.2
        rw [ey,le _ _ right] at q
        exact Nat.le_of_lt (onesBound q)
      | rest _ =>
        have ez : y = ones n := right.1.2
        exact Nat.le_of_eq (prefixLength (ey.symm.trans ez))

#print axioms shapeOf
#print axioms heightBound

theorem exactSupport {n M} (shape : Shape n M) {j} (lt : j < n) :
    ∃ x, x ∈ M ∧ x j = 1 := by
  match M with
  | [] =>
    have e : n = 0 := shape.1
    omega
  | [_] =>
    have e : n = 0 := shape.1.2
    omega
  | x::y::xs =>
    have e : y = ones n := shape.1.2
    exact ⟨y,by simp,by rw [e]; simp [ones,lt]⟩

theorem uniqueHeight {n m M} (a : Shape n M) (b : Shape m M) : n = m := by
  rcases Nat.lt_trichotomy n m with l|e|l
  · obtain ⟨x,mx,v⟩ := exactSupport b l
    have := a.2 x mx n (Nat.le_refl _)
    omega
  · exact e
  obtain ⟨x,mx,v⟩ := exactSupport a l
  have := b.2 x mx m (Nat.le_refl _)
  omega

theorem fromFixed {A : Matrix → Prop} (generated : ∀ M, A M → Finite M)
    (fixed : ∀ n, 2 ≤ n → ∀ f : Nat → Matrix, (∀ i, A (f i)) →
      (∀ i, Below n (f i)) → ¬ ∀ i j, i < j → MatLT (f j) (f i))
    (f : Nat → Matrix) (source : ∀ i, A (f i)) : ¬ ∀ i j, i < j → MatLT (f j) (f i) := by
  intro bad
  obtain ⟨n,root⟩ := shapeOf (generated _ (source 0))
  apply fixed (max 2 n) (Nat.le_max_left _ _) f source _ bad
  intro i x mx j le
  have nj := Nat.le_trans (Nat.le_max_right _ _) le
  cases i with
  | zero => exact root.2 _ mx j nj
  | succ i =>
    obtain ⟨m,h⟩ := shapeOf (generated _ (source (i+1)))
    have mn := heightBound h root (bad _ _ (Nat.zero_lt_succ _))
    exact h.2 _ mx j (Nat.le_trans mn nj)

/-- The forest order here is exactly the negation of strictly decreasing
lexicographic comparison. The finite tower hypotheses remain explicit. -/
theorem fromTowers {X D K : Type} {A : Matrix → Prop}
    (generated : ∀ M, A M → Finite M)
    (towers : ∀ n, 2 ≤ n →
      Tower (fun x y => ¬ MatLT y x) (fun t => A t ∧ Below n t) X D K)
    (f : Nat → Matrix) (source : ∀ i, A (f i)) : ¬ ∀ i j, i < j → MatLT (f j) (f i) := by
  apply fromFixed generated _ f source
  intro n ge g mem b bad
  exact (towers n ge).forest g (fun i => ⟨mem i,b i⟩)
    (fun i j lt ne => ne (bad _ _ lt))

#print axioms exactSupport
#print axioms uniqueHeight
#print axioms fromTowers

end IHMS2.Columns
