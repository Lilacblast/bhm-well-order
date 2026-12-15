import BHM.BroadStep

namespace BHM
open IHMS2 IHMS2.Columns IHMS2.Copies
variable {L R : Matrix} {M Y : Rows} {a b h p n s x y r k j v w : Nat}

def tag (i : Nat) (x : Col) : Col
  | 0 => i
  | j+1 => x j

def number (i : Nat) : Matrix → Matrix
  | [] => []
  | x::xs => tag i x :: number (i+1) xs

theorem number_append (L R : Matrix) (i : Nat) :
    number i (L ++ R) = number i L ++ number (i+L.length) R := by
  induction L generalizing i with
  | nil => simp [number]
  | cons x xs ih =>
    simp only [List.cons_append,number,List.length_cons,ih]
    rw [show i+1+xs.length = i+(xs.length+1) by omega]

@[simp] theorem number_length (L : Matrix) (i : Nat) : (number i L).length = L.length := by
  induction L generalizing i <;> simp_all [number]

theorem tag_strict {u v : Col} (i : Nat) : ColLT (tag i u) (tag i v) ↔ ColLT u v := by
  constructor
  · rintro ⟨j,e,l⟩
    cases j with
    | zero => exact False.elim (Nat.lt_irrefl _ l)
    | succ j => exact ⟨j,fun _ b => e _ (Nat.succ_lt_succ b),l⟩
  rintro ⟨j,e,l⟩
  refine ⟨j+1,?_,l⟩
  intro k a
  cases k with
  | zero => rfl
  | succ k => exact e k (Nat.lt_of_succ_lt_succ a)

theorem number_strict (i : Nat) (L R : Matrix) :
    MatLT (number i L) (number i R) ↔ MatLT L R := by
  induction L generalizing i R with
  | nil =>
    cases R with
    | nil => exact Iff.rfl
    | cons => exact iff_of_true .shorter .shorter
  | cons x xs ih =>
    cases R with
    | nil => exact by constructor <;> intro t <;> cases t
    | cons y ys =>
      rw [number,number]
      by_cases eq : x = y
      · subst y;rw [sameHead,sameHead,ih]
      have ne : tag i x ≠ tag i y := by
        intro t;exact eq (funext fun j => congrFun t (j+1))
      constructor
      · intro f
        generalize hx : tag i x = u, hy : tag i y = v at f
        cases f with
        | first c => rw [← hx,← hy] at c;exact .first ((tag_strict i).mp c)
        | rest => exact False.elim (ne (hx.trans hy.symm))
      intro f
      cases f with
      | first c => exact .first ((tag_strict i).mpr c)
      | rest => exact False.elim (eq rfl)

theorem number_cols (M Y : Rows) (a b n : Nat)
    (base : ∀ x, x < n → M 0 (a+x) = b+x)
    (data : ∀ x, x < n → ∀ j, M (j+1) (a+x) = Y j (a+x)) :
    number b (cols Y a n) = cols M a n := by
  induction n generalizing a b with
  | zero => simp [cols,number]
  | succ n ih =>
    rw [stepCols,stepCols,number]
    congr 1
    · funext j
      cases j with
      | zero => exact (base 0 (by omega)).symm
      | succ j => exact (data 0 (by omega) j).symm
    apply ih
    · intro x l
      rw [show a+1+x=a+(x+1) by omega,show b+1+x=b+(x+1) by omega]
      exact base _ (by omega)
    intro x l j
    rw [show a+1+x=a+(x+1) by omega]
    exact data _ (by omega) j

structure Indexed (M Y : Rows) (p : Nat) : Prop where
  base : ∀ x, x ≤ p → M 0 x = x
  data : ∀ x, x ≤ p → ∀ j, M (j+1) x = Y j x

theorem Indexed.prefix (o : Indexed M Y p) (l : n ≤ p+1) :
    number 0 (cols Y 0 n) = cols M 0 n :=
  number_cols _ _ _ _ _ (fun x b => o.base _ (by omega)) (fun x b => o.data _ (by omega))

theorem indexed_of_eq (f : number 0 (cols Y 0 (p+1)) = cols M 0 (p+1)) :
    Indexed M Y p := by
  let N : Rows := fun j i => tag i (fun k => Y k i) j
  have o : Indexed N Y p := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  have eq := f.symm.trans (o.prefix (Nat.le_refl _))
  have t (x) (l : x ≤ p) (j) : M j x = N j x := by
    rw [← colsRead M (Nat.lt_succ_of_le l) j,eq,colsRead _ (Nat.lt_succ_of_le l)]
  exact ⟨fun x l => t x l 0,fun x l j => t x l (j+1)⟩

#print axioms number_strict
end BHM
