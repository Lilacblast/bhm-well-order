import BHM.PointerOrder

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {Y M N : Rows} {p r s h x y i j k t w n b : Nat} {A B C D : Codes}

/-- Finite witnesses allow the argument to use infinite tables
without an order completion of the matrix order. -/
def LossAt (A B : Codes) (i j : Nat) :=
  EarlierCode A B i j ∧ lt (A j i) (B j i)

def Loss (A B : Codes) (n : Nat) := ∃ i j, i < n ∧ LossAt A B i j

def Loses (A B : Codes) := ∃ i j, LossAt A B i j

def Twin (A B : Codes) (n : Nat) := ∀ i, i < n → ∀ j, A j i = B j i

theorem Twin.flip (e : Twin A B n) : Twin B A n :=
  fun _ v _ => (e _ v _).symm

theorem LossAt.switch (e : LossAt A B i j) (l : i < n) (a : Twin A C n) (b : Twin B D n) :
    LossAt C D i j := by
  refine ⟨⟨fun u f k => ?_,fun k m => ?_⟩,?_⟩
  · rw [← a u (by omega),← b u (by omega),e.1.1 u f]
  · rw [← a i l,← b i l,e.1.2 k m]
  rw [← a i l,← b i l];exact e.2

theorem Loss.switch (e : Loss A B n) (a : Twin A C n) (b : Twin B D n) :
    Loss C D n := by
  obtain ⟨i,j,l,u⟩ := e
  exact ⟨i,j,l,u.switch l a b⟩

theorem Loss.whole (e : Loss A B n) : Loses A B := by
  obtain ⟨i,j,_,u⟩ := e;exact ⟨i,j,u⟩

theorem LossAt.exclusive (e : LossAt A B i j) (d : LossAt B A x y) : False := by
  rcases Nat.lt_trichotomy i x with l|l|l
  · exact apart _ _ e.2 (d.1.1 i l j).symm
  · subst x
    rcases Nat.lt_trichotomy j y with a|a|a
    · exact apart _ _ e.2 (d.1.2 _ a).symm
    · subst y;exact apart _ _ (tr e.2 d.2) rfl
    exact apart _ _ d.2 (e.1.2 _ a).symm
  exact apart _ _ d.2 (e.1.1 _ l _).symm

theorem Loses.asym (e : Loses A B) (d : Loses B A) : False := by
  obtain ⟨_,_,l⟩ := e;obtain ⟨_,_,b⟩ := d;exact l.exclusive b

theorem Loss.asym (e : Loss A B n) (d : Loss B A b) : False := e.whole.asym d.whole

theorem Twin.no (e : Twin A B n) : ¬ Loss A B n := by
  rintro ⟨_,_,l,u⟩;exact apart _ _ u.2 (e _ l _)

theorem lossDict (l : n ≤ b) : Dict A b B n ↔ Loss A B n := by
  rw [Dict,or_iff_right (fun t => Nat.not_lt_of_ge l t.1)]
  exact ⟨fun ⟨i,j,_,v,t,u⟩ => ⟨i,j,v,t,u⟩,
    fun ⟨i,j,v,t,u⟩ => ⟨i,j,Nat.lt_of_lt_of_le v l,v,t,u⟩⟩

theorem prefixTrace (e : SameUntil M N (p+n)) :
    Twin (trace M h p) (trace N h p) n := fun _ l => traceEq e (by omega)

theorem preJoin (e : SameUntil M N p) (f : SameUntil (drop M p) (drop N p) i) :
    SameUntil M N (p+i) := by
  intro x l j
  rcases Nat.lt_or_ge x p with a|a
  · exact e x a j
  have eq := f (x-p) (by omega) j
  simpa [drop,Nat.add_sub_of_le a] using eq

theorem firstTrace (e : Ahead M N p h) (a : Solid M (p+i)) (b : Solid N (p+i))
    (f : First (drop M p) (drop N p) i j) :
    LossAt (trace M h p) (trace N h p) i j := by
  have nz : ¬(i = 0 ∧ j < h) := by
    rintro ⟨rfl,l⟩
    have := f.2.2
    simp [drop,e.2 j l] at this
  have pre := preJoin e.1 f.1
  have step (k) (l : k ≤ j) : Ahead M N (p+i) k :=
    ⟨pre,fun v m => f.2.1 v (by omega)⟩
  refine ⟨⟨prefixTrace pre,?_⟩,?_⟩
  · intro k u
    have same := ((step k (by omega)).ptrSign (a.canon _) (b.canon _)).1.mpr (f.2.1 _ u)
    simp [trace,same]
  simp only [trace,if_neg nz]
  exact (edgeSign _ _ _).2.mpr (((step j (Nat.le_refl _)).ptrSign (a.canon _) (b.canon _)).2.mpr f.2.2)

theorem alignedTrace (e : Ahead M N p h) (a : ∀ i, i < n → Solid M (p+i))
    (b : ∀ i, i < n → Solid N (p+i)) :
    Loss (trace M h p) (trace N h p) n ↔
      ∃ i j, i < n ∧ First (drop M p) (drop N p) i j := by
  refine ⟨fun q => ?_,fun ⟨i,j,l,f⟩ => ⟨i,j,l,firstTrace e (a i l) (b i l) f⟩⟩
  rcases splitWords (drop M p) (drop N p) n with same|⟨i,l,j,f|f⟩
  · exact False.elim ((prefixTrace (preJoin e.1 same)).no q)
  · exact ⟨i,j,l,f⟩
  exact False.elim (q.asym (n:=n) (b:=n) ⟨i,j,l,firstTrace e.flip (b i l) (a i l) f⟩)

#print axioms alignedTrace
end IHMS2.Copies
