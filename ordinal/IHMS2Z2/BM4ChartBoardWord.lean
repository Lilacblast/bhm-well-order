import IHMS2Z2.BM4ChartBoardFields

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

variable (d : 0 < w)

noncomputable def line (h : Nat) (p : Num M) : Obj hM X :=
  couple (token hM X (b.ops.length w p))
    (array (fun i => b.glyph (b.stream d h p i)))

theorem lengthDef (u : NumExpr X f) : NumExpr X (fun v => b.ops.length w (f v)) := by
  unfold Ops.length Ops.mass Ops.span Ops.layout Ops.root
  have e : NumExpr X (fun _ : OrdType hM => b.ops.lit w) := NumExpr.const X _
  repeat' first | assumption | apply BinaryFn.expr b.link.mul | apply BinaryFn.expr b.link.nth | apply Unary.expr b.link.one | apply Unary.expr b.link.two

theorem lineDef (h : Nat) (u : NumExpr X f) :
    SetExpr X (fun v => b.line d h (f v)) := by
  unfold line
  apply SetExpr.couple
  · apply NumExpr.token
    exact b.lengthDef u
  apply SetExpr.arrayOf (f := fun v i => b.glyph (b.stream d h (f v) i))
  apply b.glyphDef
  apply BinaryFn.expr (b.streams d h) <;> code_solve

@[simp] theorem lineLen (h : Nat) (p : Num M) :
    len (b.line d h p) = b.ops.length w p := by
  simp only [len,line,left_couple,read_token]

@[simp] theorem lineItem (h : Nat) (p i : Num M) :
    item (b.line d h p) i = b.glyph (b.stream d h p i) := by
  rw [item,line,right_couple]
  apply arrayRow (f := fun i => b.glyph (b.stream d h p i))
  apply b.glyphDef
  apply BinaryFn.expr (b.streams d h) <;> code_solve

end Arithmetic.Board
#print axioms Arithmetic.Board.lineDef
#print axioms Arithmetic.Board.lineItem

end IHMS2.Internal.Chart
