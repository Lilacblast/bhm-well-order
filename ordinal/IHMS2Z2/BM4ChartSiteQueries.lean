import IHMS2Z2.BM4ChartSiteRecords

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

open OP Machine Inner Mirror
open Inner.Word Inner.Letter
namespace Arithmetic.Board
variable {X : Real M} {K : Tables} {w : Nat} (b : Board (model hM X) K w)
variable {i j k l n m x y z p q : Num M}
variable {f g : OrdType hM → Num M} {U V : OrdType hM → Obj hM X}
variable {P Q R A B : Obj hM X}

macro "board_rule " b:ident : tactic =>
  `(tactic| first
    | assumption
    | apply Rel1.form (Board.proof $b)
    | apply BinaryFn.expr (Bridge.join (Board.link $b))
    | apply Unary.expr (Bridge.one (Board.link $b))
    | apply Unary.expr (Bridge.two (Board.link $b))
    | apply BinaryFn.expr (Bridge.nth (Board.link $b))
    | apply Board.hasTapeDef $b
    | apply Tape.extendsDef
    | pair_rule)

theorem geomDef (h : Nat) : Query (b.Geom h) := by
  intro _ _
  unfold Geom Ops.geo Ops.node idOf
  repeat' board_rule b

theorem beginDef : Query b.Begin := by
  intro _ _
  unfold Begin Ops.beginAt Ops.node idOf
  repeat' board_rule b

theorem originDef : Query b.Origin := by
  intro _ _
  unfold Origin Ops.source Ops.node idOf
  repeat' board_rule b

theorem projectDef (h : Nat) : Binary (b.Projects h) := by
  intro _ _ _ _
  unfold Projects Ops.track Ops.node idOf tape
  repeat' board_rule b

theorem onDef (h : Nat) (a : SetExpr X U) (l : NumExpr X f) :
    Form X (fun v => b.OnSite h (U v) (f v)) := by
  unfold OnSite idOf
  apply Rel2.form (u := fun t => read (left (U t))) (v:=f) (s:=fun p z => b.O.active p h z) (b.link.active h) <;> repeat' pair_rule

theorem isExitDef (h : Nat) (a : SetExpr X U) (l : NumExpr X f) :
    Form X (fun v => b.IsExit h (U v) (f v)) := by
  unfold IsExit idOf
  apply Rel2.form (u := fun t => read (left (U t))) (v:=f) (s:=fun p z => b.O.exit p h z) (b.link.exit h) <;> repeat' pair_rule

end Arithmetic.Board
#print axioms Arithmetic.Board.geomDef
#print axioms Arithmetic.Board.projectDef
#print axioms Arithmetic.Board.onDef

end IHMS2.Internal.Chart
