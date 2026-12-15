import IHMS2Z2.BM4ChartIncreasingOrigins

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

variable {p q : OrdType hM → Pool hM X}

theorem familyConst (d : Invariant P) : Family (fun _ => P) := fun _ a b => d a b

theorem Family.pull (a : Family p) (s : Var X i) : Family (fun v => p (i v)) := by
  intro j f U t b c
  exact a (i := fun v => i (j v)) (s.comp t) b c

theorem Family.use (a : Family p) (d : NumExpr X f) (s : SetExpr X U) :
    Form X (fun v => p v (f v) (U v)) := a (input X) d s

theorem offersFamily (s : SetExpr X U) : Family (fun v => D.Offers (U v)) := by
  intro i f V r a b
  unfold Offers
  exact D.allowDef (U := fun v => row (U (i v)) (f v))
    (SetExpr.row (U := fun v => U (i v)) (SetExpr.pull (U := U) s r) a) b

def Meet (P : Pool hM X) (R : Obj hM X) : Pool hM X :=
  fun i x => P i x ∧ D.Offers R i x

theorem meetFamily (a : Family p) (u : SetExpr X U) :
    Family (fun v => D.Meet (p v) (U v)) := by
  intro i f V r s w
  exact (a r s w).and (D.offersFamily u r s w)

theorem afterFamily (a : Family p) (b : NumExpr X f) (u : SetExpr X U) :
    Family (fun v => D.After (p v) (f v) (U v)) := by
  intro j g V l r s
  exact (a l r s).and ((NumExpr.lt (f := fun v => f (j v)) (NumExpr.pull (f := f) b l) r).and
    (D.eDef (U := fun v => U (j v)) (SetExpr.pull (U := U) u l) s).not)

theorem eligFamily (a : Family p) (b : NumExpr X f) (u : SetExpr X U) :
    Form X (fun v => D.Elig (p v) (f v) (U v)) :=
  (Family.use a b u).and (D.bigDef (p := fun v => D.After (p v) (f v) (U v))
    (D.afterFamily a b u))

theorem leastFamily (a : Family p) (b : NumExpr X f) (u : SetExpr X U) :
    Form X (fun v => D.Least (p v) (f v) (U v)) := by
  unfold Least
  apply Scheme.and (D.eligFamily a b u)
  apply Form.allN
  apply Form.allS
  apply Scheme.imp
  · apply D.eligFamily (p := fun v => p (fst (fst v))) (Family.pull a (input X).fst.fst)
      <;> code_solve
  apply D.vDef <;> code_solve

def Bound (P : Pool hM X) (R : Obj hM X) :=
  ∀ i x, D.Elig P i x → D.V (D.val (row R i)) x

theorem boundFamily (a : Family p) (u : SetExpr X U) :
    Form X (fun v => D.Bound (p v) (U v)) := by
  unfold Bound
  apply Form.allN
  apply Form.allS
  apply Scheme.imp
  · apply D.eligFamily (p := fun v => p (fst (fst v))) (Family.pull a (input X).fst.fst)
      <;> code_solve
  repeat' first | apply D.vDef | apply D.valDef | code_rule

end Gap
end Inner
#print axioms Inner.Gap.leastFamily
#print axioms Inner.Gap.boundFamily

end IHMS2.Internal.Chart
