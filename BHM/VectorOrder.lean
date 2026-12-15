import BHM.FullProgram

namespace BHM.Engine
open IHMS2 IHMS2.Columns IHMS2.Copies IHMS2.Spine
variable {M N : Rows} {L R : Matrix} {p n k i j b s r d t x y h u w m : Nat}

abbrev Vec := List Nat
abbrev Data := List Vec

def unpad (v : Vec) : Col := fun j => v[j]?.getD 0

def pad (n : Nat) (c : Col) : Vec := (List.range n).map c

def read (a : Data) : Matrix := a.map unpad
def pack (n : Nat) (L : Matrix) : Data := L.map (pad n)

def vLT (v w : Vec) := List.lex v w (fun x y => decide (x < y))

def clean : Vec → Vec
  | [] => []
  | x::xs =>
    let t := clean xs
    if x = 0 ∧ t = [] then [] else x::t

/-- The first physical row stays present on a stored column. -/
def trim : Vec → Vec
  | [] => []
  | x::xs => x::clean xs

def matLT (a b : Data) := List.lex (a.map trim) (b.map trim) vLT

def normalized (v : Vec) := ∀ i, i < v.length → ∃ k, i ≤ k ∧ unpad v k ≠ 0

variable {v w : Vec} {c e : Col}

@[simp] theorem unpadZero (i) : unpad [] i = 0 := rfl
@[simp] theorem unpadFirst : unpad (x::v) 0 = x := rfl
@[simp] theorem unpadAfter : unpad (x::v) (i+1) = unpad v i := rfl

theorem unpadClean (v) : unpad (clean v) = unpad v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [clean];split
    next b =>
      obtain ⟨rfl,z⟩ := b
      rw [z] at ih
      funext j;cases j with
      | zero => rfl
      | succ k => exact congrFun ih k
    funext j;cases j with
    | zero => rfl
    | succ k => exact congrFun ih k

theorem unpadTrim (v) : unpad (trim v) = unpad v := by
  cases v with
  | nil => rfl
  | cons a v =>
    funext j;cases j with
    | zero => rfl
    | succ k => exact congrFun (unpadClean v) k

theorem cleanNorm (v) : normalized (clean v) := by
  induction v with
  | nil => simp [clean,normalized]
  | cons a v ih =>
    rw [clean];split
    next => simp [normalized]
    next bad =>
      intro i l
      by_cases z : clean v = []
      · simp [z] at l
        exact ⟨0,by omega,by simp;exact fun u => bad ⟨u,z⟩⟩
      rw [List.length_cons] at l
      have pos := List.length_pos_iff.mpr z
      obtain ⟨k,a,b⟩ := ih (i-1) (by omega)
      exact ⟨k+1,by omega,b⟩

theorem normalized.tail (e : normalized (x::v)) : normalized v := by
  intro i l
  obtain ⟨k,b,d⟩ := e (i+1) (by simpa using l)
  cases k with
  | zero => omega
  | succ k => exact ⟨k,by omega,d⟩

theorem colHead : ColLT c e ↔ c 0 < e 0 ∨
    (c 0 = e 0 ∧ ColLT (fun j => c (j+1)) (fun j => e (j+1))) := by
  constructor
  · rintro ⟨j,v,t⟩
    cases j with
    | zero => exact .inl t
    | succ j => exact .inr ⟨v 0 (by omega),j,fun i l => v _ (by omega),t⟩
  rintro (l|⟨a,j,v,t⟩)
  · exact ⟨0,by intro _ l;omega,l⟩
  refine ⟨j+1,?_,t⟩
  intro i l;cases i with
  | zero => exact a
  | succ i => exact v i (by omega)

theorem zeroBefore (a : normalized w) (ne : w ≠ []) : ColLT (unpad []) (unpad w) := by
  have ex : ∃ k, unpad w k ≠ 0 := by
    obtain ⟨k,_,t⟩ := a 0 (List.length_pos_iff.mpr ne)
    exact ⟨k,t⟩
  obtain ⟨k,t,l⟩ := leastWitness ex
  exact ⟨k,fun i b => Eq.symm (Classical.byContradiction fun u => Nat.not_le_of_gt b (l i u)),
    Nat.pos_of_ne_zero t⟩

theorem vSign (a : normalized v) (b : normalized w) :
    vLT v w = true ↔ ColLT (unpad v) (unpad w) := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => exact iff_of_false (by decide) colIrrefl
    | cons x xs => exact iff_of_true rfl (zeroBefore b (by simp))
  | cons x xs ih =>
    cases w with
    | nil =>
      refine iff_of_false (by simp [vLT,List.lex]) ?_
      rintro ⟨_,_,t⟩;simp at t
    | cons y ys =>
      rw [colHead]
      simpa only [vLT,List.lex,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        beq_iff_eq,unpadFirst,unpadAfter] using
        (or_congr Iff.rfl (and_congr Iff.rfl (ih a.tail b.tail)) :
          (x < y ∨ x = y ∧ vLT xs ys = true) ↔
            x < y ∨ x = y ∧ ColLT (unpad xs) (unpad ys))

#print axioms vSign

theorem vPair (x y : Nat) (v w : Vec) :
    vLT (x::v) (y::w) = true ↔ x < y ∨ x = y ∧ vLT v w = true := by
  simp [vLT,List.lex]

theorem trimSign (a : v ≠ []) (b : w ≠ []) :
    vLT (trim v) (trim w) = true ↔ ColLT (unpad v) (unpad w) := by
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil a
  obtain ⟨y,ys,rfl⟩ := List.exists_cons_of_ne_nil b
  rw [colHead,trim,trim,vPair,vSign (cleanNorm _) (cleanNorm _),unpadClean,unpadClean]
  rfl

theorem normEq (a : normalized v) (b : normalized w) (e : unpad v = unpad w) : v = w := by
  induction v generalizing w with
  | nil =>
    by_cases z : w = []
    · exact z.symm
    exact False.elim (colIrrefl (by simpa only [e] using (zeroBefore b z)))
  | cons x xs ih =>
    cases w with
    | nil =>
      have t := zeroBefore a (by simp)
      rw [e] at t;exact False.elim (colIrrefl t)
    | cons y ys =>
      exact List.cons.injEq _ _ _ _ |>.mpr
        ⟨congrFun e 0,ih a.tail b.tail (by funext i;exact congrFun e (i+1))⟩

theorem trimEq (a : v ≠ []) (b : w ≠ []) :
    trim v = trim w ↔ unpad v = unpad w := by
  constructor
  · intro z;rw [← unpadTrim v,← unpadTrim w,z]
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil a
  obtain ⟨y,ys,rfl⟩ := List.exists_cons_of_ne_nil b
  intro e;rw [trim,trim,List.cons.injEq]
  refine ⟨congrFun e 0,normEq (cleanNorm _) (cleanNorm _) ?_⟩
  rw [unpadClean,unpadClean]
  funext i;exact congrFun e (i+1)

def proper (a : Data) := ∀ v ∈ a, v ≠ []

theorem matPair : MatLT (c::L) (e::R) ↔ ColLT c e ∨ (c = e ∧ MatLT L R) := by
  constructor
  · intro m
    cases m with
    | first l => exact .inl l
    | rest t => exact .inr ⟨rfl,t⟩
  rintro (l|⟨rfl,t⟩)
  · exact .first l
  exact .rest t

theorem matSign {a b} (l : proper a) (t : proper b) :
    matLT a b = true ↔ MatLT (read a) (read b) := by
  induction a generalizing b with
  | nil =>
    cases b
    · exact iff_of_false (by decide) matIrrefl
    exact iff_of_true rfl .shorter
  | cons v a ih =>
    cases b with
    | nil => exact iff_of_false (by simp [matLT,List.lex]) (by intro m;cases m)
    | cons w b =>
      have vl := l _ List.mem_cons_self
      have wl := t _ List.mem_cons_self
      have y := ih (b:=b) (fun z m => l _ (List.mem_cons_of_mem _ m))
        (fun z m => t _ (List.mem_cons_of_mem _ m))
      simp only [matLT,List.map_cons,List.lex,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
        trimSign vl wl,trimEq vl wl,read,matPair] at y ⊢
      rw [y]

#print axioms trimSign
#print axioms trimEq
#print axioms matSign
end BHM.Engine
