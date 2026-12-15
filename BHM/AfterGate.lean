import BHM.TraceShift

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

def resumeAt (h n : Nat) (A : Codes) : Codes :=
  fun j i => if i = 0 ∧ j < h then star 0 else A j (n+i)

theorem Exact.loss (e : Exact A B C D) (m : Loses A B) : Loses C D := by
  obtain ⟨i,j,a,b⟩ := m
  exact ⟨i,j,e.orig a,(e i j (e.orig a)).2.mp b⟩

theorem Exact.order (e : Exact A B C D) : Loses A B ↔ Loses C D :=
  ⟨e.loss,e.back.loss⟩

theorem Exact.same (e : Exact A A C D) : C = D := by
  funext j i
  have m : EarlierCode A A i j := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  exact (e i j (e.orig m)).1.mp rfl

theorem lowerDelay (l : b ≤ u) (n x y : Nat) :
    (edge b x = edge (u+n) y ↔ extendNum n (edge b x) = edge u y) ∧
    (lt (edge b x) (edge (u+n) y) ↔ lt (extendNum n (edge b x)) (edge u y)) := by
  unfold edge;split <;> split <;> split <;> simp [extendNum,lt] <;> omega

theorem delayExact (M : Rows) (l : b ≤ u) (n) :
    Exact (trace M h b) (trace M h (u+n)) (delayCode n (trace M h b)) (resumeAt h n (trace M h u)) := by
  intro i j _
  by_cases eq : i = 0 ∧ j < h
  · simp only [delayCode,castWord,trace,if_pos eq,extendNum,resumeAt]
    exact ⟨trivial,trivial⟩
  simp only [delayCode,castWord,trace,resumeAt,if_neg eq,if_neg (by omega : ¬(n+i = 0 ∧ j < h)),
    ← Nat.add_assoc]
  exact lowerDelay l n _ _

theorem resumeSign (e : EarlierCode A B n h) :
    Loses A B ↔ Loses (resumeAt h n A) (resumeAt h n B) := by
  constructor
  · rintro ⟨i,j,a,b⟩
    have fit : ¬ BeforeCell i j n h := fun l => apart _ _ b (e.cell l)
    unfold BeforeCell at fit
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ i)
    refine ⟨k,j,earlierOf (fun t u v => ?_),?_⟩
    · unfold resumeAt
      split
      · rfl
      exact a.cell (by unfold BeforeCell at *;omega)
    simpa only [resumeAt,if_neg (by omega : ¬(k = 0 ∧ j < h))] using b
  rintro ⟨i,j,a,b⟩
  have nz : ¬(i = 0 ∧ j < h) := by
    intro eq
    simp only [resumeAt,if_pos eq] at b
    exact apart _ _ b rfl
  refine ⟨n+i,j,earlierOf (fun t u v => ?_),?_⟩
  · by_cases l : BeforeCell t u n h
    · exact e.cell l
    unfold BeforeCell at l v
    have q := a.cell (i:=t-n) (j:=u) (by unfold BeforeCell;omega)
    simpa only [resumeAt,if_neg (by omega : ¬(t-n = 0 ∧ u < h)),
      Nat.add_sub_of_le (by omega : n ≤ t)] using q
  simpa only [resumeAt,if_neg nz] using b

theorem earlierCover (l : b ≤ u) (k : b ≤ q)
    (twin : EarlierCode (trace M h q) (trace M h u) n h) (order : ¬Loses (trace M h u) (trace M h q))
    (ok : ¬Loses (trace M h b) (trace M h (u+n))) :
    ¬Loses (trace M h b) (trace M h (q+n)) := by
  rw [(delayExact M k n).order]
  rw [(delayExact M l n).order] at ok
  exact noChain ok (fun low => order ((resumeSign twin.rev).mpr low))

theorem Repeat.seamResume (a : Repeat M h r d s) :
    resumeAt h (r+d-s) (trace M h s) = delayCode (r+d-s) (trace M h r) := by
  have eq := delayExact (h:=h) M a.main.mem.le (r+d-s)
  rw [Nat.add_sub_of_le (Nat.le_of_lt a.site.near.2.1),a.ins.traceBase (Nat.le_refl _)] at eq
  exact eq.same.symm

#print axioms delayExact
#print axioms earlierCover
#print axioms Repeat.seamResume
end IHMS2.Copies
