import BHM.SourceForest

namespace IHMS2.Columns
open Real Cell Copies Marked

variable {m n i : Nat} {L R : Matrix}

def rows (L : Matrix) : Rows := fun j i => (L[i]?.getD zero) j

def serial (m : Nat) : Matrix → Text
  | [] => []
  | x::xs => line (fun j => num (x j)) 0 m ++ serial m xs

theorem basePad (b : Below m L) : blank (encode (rows L)) m := by
  intro t j h
  by_cases e : t < L.length
  · simp [encode,rows,List.getElem?_eq_getElem e,b L[t] (List.getElem_mem e) j h]
  simp [encode,rows,List.getElem?_eq_none (Nat.le_of_not_lt e),zero]

theorem serializeAt {M : Rows} (p : 0 < m)
    (e : ∀ j t, M j (i+t) = rows L j t) :
    span (original M) m i L.length = serial m L := by
  induction L generalizing i with
  | nil => simp [span,line,serial]
  | cons x xs ih =>
    rw [List.length_cons,Nat.add_comm,spanAdd p,spanSingle,serial]
    have f : (fun j => original M j i) = fun j => num (x j) := by
      funext j;apply congrArg num
      simpa [rows] using e j 0
    rw [f,ih]
    intro j t;rw [Nat.add_assoc,Nat.add_comm 1 t,e]
    simp [rows]

theorem serialize (p : 0 < m) (L) : columns (rows L) m L.length = serial m L :=
  serializeAt p (by intro j t;rw [Nat.zero_add])

theorem lineStart {f g : Nat → Cell} {j : Nat} {u v : Text}
    (lo : i ≤ j) (hi : j < i+n) (same : ∀ t, i ≤ t → t < j → f t = g t)
    (l : earlierCell (f j) (g j)) : side.lt (line f i n ++ u) (line g i n ++ v) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [line,line,List.cons_append,List.cons_append]
    rcases Nat.eq_or_lt_of_le lo with rfl|e
    · exact .inl l
    exact .inr ⟨same _ (Nat.le_refl _) e,ih e (by omega) fun t d => same _ (by omega)⟩

theorem serialStrict (p : 0 < m) (a : Below m L) (b : Below m R) (lt : MatLT L R) :
    side.lt (serial m L) (serial m R) := by
  induction lt with
  | shorter =>
    cases m with
    | zero => omega
    | succ m => exact trivial
  | @first x y xs ys q =>
    obtain ⟨j,g,h⟩ := q
    have bound : j < m := by
      apply Nat.lt_of_not_ge;intro r
      rw [a x List.mem_cons_self j r,b y List.mem_cons_self j r] at h
      omega
    rw [serial,serial]
    exact lineStart (j:=j) (Nat.zero_le _) (by omega) (fun _ _ l => congrArg num (g _ l)) h
  | rest q ih =>
    rw [serial,serial,appendStrict]
    exact ih (fun _ u => a _ (List.mem_cons_of_mem _ u)) (fun _ u => b _ (List.mem_cons_of_mem _ u))

def Certified (L : Matrix) := ∃ len, BSource (rows L) L.length len

theorem certifiedTable (p : 0 < m) (d : Certified L) (b : Below m L) :
    Table m (serial m L) := by
  obtain ⟨len,t⟩ := d
  exact ⟨⟨m,L.length,len⟩,rows L,rfl,t,basePad b,(serialize p L).symm⟩

theorem fixedHeight (p : 0 < m) (f : Nat → Matrix) (d : ∀ i, Certified (f i))
    (b : ∀ i, Below m (f i)) : ¬ ∀ i j, i < j → MatLT (f j) (f i) := by
  intro bad
  exact tableWell p (fun i => serial m (f i)) (fun i => certifiedTable p (d i) (b i))
    (fun i j l => side.rev.mpr (serialStrict p (b j) (b i) (bad _ _ l)))

theorem certifiedDescent (f : Nat → Matrix) (d : ∀ i, Finite (f i) ∧ Certified (f i)) :
    ¬ ∀ i j, i < j → MatLT (f j) (f i) :=
  fromFixed (A:=fun L => Finite L ∧ Certified L) (fun _ q => q.1)
    (fun m h g mem b => fixedHeight (by omega) g (fun i => (mem i).2) b) f d

#print axioms serialStrict
#print axioms fixedHeight
#print axioms certifiedDescent
end IHMS2.Columns
