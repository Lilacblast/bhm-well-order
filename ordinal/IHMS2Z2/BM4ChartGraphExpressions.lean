import IHMS2Z2.BM4ChartArithmeticGraphs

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

open Inner OP Machine
variable {X : Real M}
namespace Mirror
variable {u v w : OrdType hM → Num M}

theorem pushNum {η : OrdType hM → Val (model hM X) B}
    (e : AssignmentExpr η) (d : NumExpr X u) :
    AssignmentExpr (fun v => (η v).pushBound (sort := N) (u v)) := by
  constructor
  · intro s j
    cases j with
    | here => exact d
    | there i => exact e.bound i
  · exact fun j => e.free j

theorem Rel2.form {r : Nat → Nat → Prop} {s : Num M → Num M → Prop}
    (d : Rel2 (M := model hM X) r s) (e : NumExpr X u) (l : NumExpr X v) :
    Form X (fun t => s (u t) (v t)) := by
  obtain ⟨φ,_,_,a⟩ := d (B := [N,N]) Twin.top.up Twin.top
  have k := pushNum (pushNum (AssignmentExpr.const Env.empty) e) l
  exact (k.formula φ).congr (fun t => a _)

theorem Rel3.form {r : Nat → Nat → Nat → Prop} {s : Num M → Num M → Num M → Prop}
    (d : Rel3 (M := model hM X) r s) (e : NumExpr X u) (l : NumExpr X v)
    (z : NumExpr X w) : Form X (fun t => s (u t) (v t) (w t)) := by
  obtain ⟨φ,_,_,a⟩ := d (B := [N,N,N]) Twin.top.up.up Twin.top.up Twin.top
  have k := pushNum (pushNum (pushNum (AssignmentExpr.const Env.empty) e) l) z
  exact (k.formula φ).congr (fun t => a _)

theorem Unary.expr {f : Nat → Nat} {g : Num M → Num M}
    (d : Unary (M := model hM X) f g) (e : NumExpr X u) :
    NumExpr X (fun t => g (u t)) := by
  apply NumExpr.ofGraph
  exact Rel2.form (r := fun i j => f i = j) (s := fun i j => g i = j) (X := X) d (e.pull (input X).fst) (Var.number (input X).snd)

theorem BinaryFn.expr {f : Nat → Nat → Nat} {g : Num M → Num M → Num M}
    (d : BinaryFn (M := model hM X) f g) (e : NumExpr X u) (l : NumExpr X v) :
    NumExpr X (fun t => g (u t) (v t)) := by
  apply NumExpr.ofGraph
  exact Rel3.form (r := fun i j k => f i j = k) (s := fun i j k => g i j = k) (X := X) d (e.pull (input X).fst) (l.pull (input X).fst) (Var.number (input X).snd)

end Mirror

#print axioms Mirror.Unary.expr
#print axioms Mirror.BinaryFn.expr

end IHMS2.Internal.Chart
