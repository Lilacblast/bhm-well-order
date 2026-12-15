import IHMS2Z2.BM4ChartPrepend

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

open OrdinalChart (Code IsWellOrder InitialIso Below)
open OrdinalTypes (Label OrdType typeOf)
variable {hM : Theory.Models M Z2}

variable {a b c d e f x y z u v w : OrdType hM}

open OP Machine
variable {X : Real M}

namespace Inner

variable {i j k : OrdType hM → OrdType hM} {f g : OrdType hM → Num M}
variable {p r : OrdType hM → Prop}

variable {U V W : OrdType hM → SetOf hM X}

variable {R S T : SetOf hM X}

variable {L : Num M → SetOf hM X → SetOf hM X → Prop}
variable {i' j' n m : Num M}
open DiagramColumns (below_succ below_zero)

namespace Gap
variable (D : Gap hM X)
variable {A B C F Y Z : Obj hM X}
variable {O P Q : Pool hM X}

noncomputable def addr (T : Obj hM X) := get T (zero M)
noncomputable def payload (T : Obj hM X) := row T (succ (zero M))

theorem store (i : Num M) (Y : Obj hM X) :
    ∃ T : Obj hM X, addr T = i ∧ payload T = Y := by
  obtain ⟨S,a,_⟩ := patch Y (succ (zero M)) Y
  obtain ⟨T,b,c⟩ := patch S (zero M) (token hM X i)
  exact ⟨T,by rw [addr,get,b,read_token],by
    rw [payload,c _ (Ne.symm (below_ne hM (self_succ hM _))),a]⟩

def Resid (P : Pool hM X) (n : Num M) (F : Obj hM X) : Pool hM X :=
  fun i x => P i x ∧ ∀ j, below j n →
    below (addr (row F j)) i ∧ ¬D.E (payload (row F j)) x

def Stuck (P : Pool hM X) (n : Num M) (F : Obj hM X) :=
  D.Big (D.Resid P n F) ∧ ¬D.Solved (D.Resid P n F)

def Move (P : Pool hM X) (n : Num M) (F S : Obj hM X) :=
  (∀ i, below i n → row F i = row S i) ∧
  D.Least (D.Resid P n F) (addr (row S n)) (payload (row S n))

theorem residDef (d : Invariant P) (n : Num M) (F : Obj hM X) :
    Invariant (D.Resid P n F) := by
  intro _ _ _ _
  unfold Resid addr payload
  repeat' first | apply d | apply D.eDef | code_rule

theorem residFamily (d : Invariant P) (a : NumExpr X f) (s : SetExpr X U) :
    Family (fun v => D.Resid P (f v) (U v)) := by
  intro i g V r b t
  have u : NumExpr X (fun v => f (i v)) := NumExpr.pull (f := f) a r
  have w : SetExpr X (fun v => U (i v)) := SetExpr.pull (U := U) s r
  unfold Resid addr payload
  apply Scheme.and (d b t)
  apply Form.allN
  apply Scheme.imp
  · apply NumExpr.lt
    · code_solve
    · exact NumExpr.up (f := fun v => f (i v)) u
  have q : SetExpr X (fun v => U (i (fst v))) := SetExpr.up (U := fun v => U (i v)) w
  repeat' first | apply D.eDef | code_rule

theorem stuckDef (d : Invariant P) : Invariant (D.Stuck P) := by
  intro f U a b
  exact (D.bigDef (p := fun v => D.Resid P (f v) (U v)) (D.residFamily d a b)).and
    (D.solvedFamily (p := fun v => D.Resid P (f v) (U v)) (D.residFamily d a b)).not

theorem moveDef (d : Invariant P) : Transition (D.Move P) := by
  intro f U V a b c
  unfold Move
  apply Scheme.and
  · code_solve
  apply D.leastFamily (p := fun v => D.Resid P (f v) (U v)) (D.residFamily d a b)
    <;> (first | unfold addr | unfold payload) <;> code_solve

theorem residPrefix (P : Pool hM X)
    (r : ∀ i, below i n → row R i = row S i) :
    D.Resid P n R = D.Resid P n S := by
  funext j x
  apply propext
  constructor
  · exact fun ⟨m,t⟩ => ⟨m,fun i h => by rw [←r i h];exact t i h⟩
  · exact fun ⟨m,t⟩ => ⟨m,fun i h => by rw [r i h];exact t i h⟩

theorem residNext (P : Pool hM X) (n : Num M) (R : Obj hM X) :
    D.Resid P (succ n) R =
    D.After (D.Resid P n R) (addr (row R n)) (payload (row R n)) := by
  funext j x
  apply propext
  constructor
  · exact fun ⟨w,g⟩ => ⟨⟨w,fun i l => g i ((below_succ hM i n).mpr (.inl l))⟩,
      g n (self_succ hM n)⟩
  rintro ⟨⟨w,g⟩,c⟩
  refine ⟨w,fun i l => ?_⟩
  rcases (below_succ hM i n).mp l with r|rfl
  · exact g i r
  · exact c

end Gap
end Inner
#print axioms Inner.Gap.stuckDef
#print axioms Inner.Gap.moveDef

end IHMS2.Internal.Chart
