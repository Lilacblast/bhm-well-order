import BHM.VectorOrder

namespace BHM.Engine
open IHMS2 IHMS2.Columns IHMS2.Copies IHMS2.Spine
variable {M N : Rows} {L R : Matrix} {p n k i j b s r d t x y h u w m : Nat}

variable {c e : Col}

def Ends (n : Nat) (c : Col) := ∀ j, n ≤ j → c j = 0

@[simp] theorem padLength (n c) : (pad n c).length = n := by simp [pad]

theorem padAt (c : Col) (l : i < n) : unpad (pad n c) i = c i := by
  simp [unpad,pad,List.getElem?_range l]

theorem padEnds (c : Col) (n) : Ends n (unpad (pad n c)) := by
  intro i l;unfold unpad
  rw [List.getElem?_eq_none (by simpa using l)];rfl

theorem padId (a : Ends n c) : unpad (pad n c) = c := by
  funext i
  rcases Nat.lt_or_ge i n with l|l
  · exact padAt c l
  rw [padEnds c n i l,a i l]

theorem padEq (a : Ends n c) (b : Ends n e) : pad n c = pad n e ↔ c = e :=
  ⟨fun t => by rw [← padId a,t,padId b],fun t => congrArg (pad n) t⟩

theorem padNext (c : Col) (n : Nat) :
    pad (n+1) c = c 0 :: pad n (fun j => c (j+1)) := by
  simp [pad,List.range_succ_eq_map,Function.comp_def]

theorem padSign (a : Ends n c) (b : Ends n e) : vLT (pad n c) (pad n e) = true ↔ ColLT c e := by
  induction n generalizing c e with
  | zero =>
    have eq : c = e := by funext j;rw [a j (Nat.zero_le j),b j (Nat.zero_le j)]
    subst e;exact iff_of_false (by simp [pad,vLT,List.lex]) colIrrefl
  | succ n ih =>
    rw [colHead,padNext,padNext,vPair,ih (fun _ l => a _ (Nat.succ_le_succ l))
      (fun _ l => b _ (Nat.succ_le_succ l))]

theorem packId (t : Below n L) : read (pack n L) = L := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    change unpad (pad n c) :: read (pack n L) = _
    rw [padId (t c List.mem_cons_self),ih (fun z hz => t z (List.mem_cons_of_mem _ hz))]

def Fits (M : Rows) (w n : Nat) := ∀ x, x < w → ∀ j, n ≤ j → M j x = 0

theorem belowRows (a : Below n L) : Fits (rows L) L.length n := by
  intro x v j l
  simp [rows,List.getElem?_eq_getElem v,a _ (List.getElem_mem v) j l]

theorem colsBelow (a : Fits M w n) (fit : x+t ≤ w) : Below n (cols M x t) := by
  intro z m j l
  obtain ⟨i,b,rfl⟩ := List.mem_map.mp m
  have := List.mem_range.mp b
  exact a _ (by omega) _ l

variable {a b' : Data} {X Y Z : Option Data}

def width : Data → Nat
  | [] => 0
  | v::vs => max v.length (width vs)

def Rect (n : Nat) (a : Data) := ∀ v ∈ a, v.length = n

theorem widthBound {v : Vec} (m : v ∈ a) : v.length ≤ width a := by
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    rw [width]
    rcases List.mem_cons.mp m with e|t
    · subst x;omega
    have := ih t
    omega

@[simp] theorem readLen (a : Data) : (read a).length = a.length := List.length_map unpad

theorem readBelow (a : Data) : Below (width a) (read a) := by
  intro c m j l
  obtain ⟨v,t,rfl⟩ := List.mem_map.mp m
  rw [unpad,List.getElem?_eq_none (Nat.le_trans (widthBound t) l)]
  rfl

theorem stored (a : Data) : Fits (rows (read a)) a.length (width a) := by
  simpa only [readLen] using belowRows (readBelow a)

theorem uniform (n L) : Rect n (pack n L) := by
  intro v m
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
  rw [padLength]

theorem properPack (l : 0 < n) (L) : proper (pack n L) := by
  intro v m eq
  have := uniform n L v m
  rw [eq,List.length_nil] at this;omega

theorem positiveWidth (t : proper a) (l : a.length = p+1) : 0 < width a := by
  cases a with
  | nil => simp at l
  | cons x xs =>
    have := mt List.length_eq_zero_iff.mp (t x List.mem_cons_self)
    rw [width];omega

end BHM.Engine
