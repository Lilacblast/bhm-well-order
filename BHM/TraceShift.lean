import BHM.GateChoice

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

def castWord (f : Letter → Letter) (A : Codes) : Codes := fun j i => f (A j i)

def extendStar (r d : Nat) : Letter → Letter
  | star p => star (if p ≤ r then p else p+d)
  | x => x

def extendNum (n : Nat) : Letter → Letter
  | num k => num (n+k)
  | x => x

abbrev liftCode (r d : Nat) := castWord (extendStar r d)
abbrev delayCode (n : Nat) := castWord (extendNum n)

theorem Loses.mapCode {f : Letter → Letter} (mono : ∀ x y, lt x y → lt (f x) (f y))
    (l : Loses A B) : Loses (castWord f A) (castWord f B) := by
  obtain ⟨i,j,p,b⟩ := l
  exact ⟨i,j,earlierOf fun _ _ a => congrArg f (p.cell a),mono _ _ b⟩

theorem mapCodeIff {f : Letter → Letter} (mono : ∀ x y, lt x y → lt (f x) (f y)) :
    Loses (castWord f A) (castWord f B) ↔ Loses A B := by
  refine ⟨fun a => ?_,fun b => b.mapCode mono⟩
  rcases Loses.tri A B with d|d|d
  · subst B;exact False.elim (a.asym a)
  · exact d
  exact False.elim (a.asym (d.mapCode mono))

@[simp] theorem liftSign : Loses (liftCode r d A) (liftCode r d B) ↔ Loses A B := by
  apply mapCodeIff
  intro x y;cases x <;> cases y <;> simp [extendStar,lt]
  split <;> split <;> omega

@[simp] theorem delaySign : Loses (delayCode n A) (delayCode n B) ↔ Loses A B := by
  apply mapCodeIff
  intro x y;cases x <;> cases y <;> simp [extendNum,lt]

theorem gateLift (A : Codes) (r d n j : Nat) :
    gate (liftCode r d A) n j = liftCode r d (gate A n j) := by
  funext k i
  simp only [gate,liftCode,castWord]
  split
  · rfl
  split <;> simp [extendStar]

theorem fixedTrace (M : Rows) (d) (l : u ≤ r) :
    liftCode r d (trace M h u) = trace M h u := by
  funext j i;unfold liftCode castWord trace
  split
  · simp [extendStar]
  unfold edge
  split
  next e => simp [extendStar,Nat.le_trans e l]
  rfl

theorem Insert.shiftTrace (a : Insert M N r d h) (l : Moves h k r u) :
    trace N k (u+d) = liftCode r d (trace M k u) := by
  rcases l with l|⟨rfl,v⟩
  · funext j i;unfold liftCode castWord trace
    split
    · simp [extendStar]
    rw [show u+d+i=u+i+d by omega,a.ptrShift (by omega : r < u+i)]
    by_cases t : ptr M j (u+i) ≤ r
    · simp [t,edge,Nat.le_trans t (Nat.le_of_lt l),extendStar];omega
    rw [if_neg t]
    unfold edge;split <;> split <;> simp [extendStar,t] <;> omega
  rw [a.traceBase v,fixedTrace _ _ (Nat.le_refl _)]

theorem Insert.shiftBar (a : Insert M N r d h) (l : Moves h k r q) (x) :
    bar N k (q+d) (x+d) = liftCode r d (bar M k q x) := by
  unfold bar;rw [a.shiftTrace l,Nat.add_sub_add_right,gateLift]

theorem Insert.leftSign (a : Insert M N r d h) (l : u ≤ r) (b : r < x) :
    Loses (trace M k u) (trace N k (x+d)) ↔ Loses (trace M k u) (trace M k x) := by
  rw [a.shiftTrace (movesOf b),← liftSign (r:=r) (d:=d) (A:=trace M k u) (B:=trace M k x),fixedTrace _ _ l]

#print axioms Insert.shiftTrace
end IHMS2.Copies
