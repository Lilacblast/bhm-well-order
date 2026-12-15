import IHMS2Z2.BM4ChartPrintedSites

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

noncomputable abbrev O : Ops (Num M) := b.ops

noncomputable def site (i : Num M) (P : Obj hM X) := couple (token hM X i) P
noncomputable def idOf (P : Obj hM X) := read (left P)
noncomputable def tape (P : Obj hM X) := right P

@[simp] theorem idOf_site (i : Num M) (P : Obj hM X) : idOf (site i P) = i := by
  simp [site,idOf]
@[simp] theorem tape_site (i : Num M) (P : Obj hM X) : tape (site i P) = P := by
  simp [site,tape]

noncomputable def focus (P : Obj hM X) (i : Num M) :=
  site (M:=M) (b.O.point (idOf P) i) (tape P)

def HasTape (P : Obj hM X) :=
  Tape.Good (tape P) ∧ b.O.floor (idOf P) = Tape.count (tape P)
def Geom (h : Nat) (P : Obj hM X) :=
  b.HasTape P ∧ b.ok (b.O.geo h (idOf P))

def Begin (P : Obj hM X) := b.HasTape P ∧ b.ok (b.O.beginAt (idOf P))

def Origin (P : Obj hM X) := b.HasTape P ∧ b.ok (b.O.source (idOf P))

def Projects (h : Nat) (P Q : Obj hM X) :=
  ∃ a : Num M, Tape.Extends (tape P) (tape Q) a ∧
    b.ok (b.O.track h (idOf P) (idOf Q) a)

def OnSite (h : Nat) (P : Obj hM X) (x : Num M) := b.O.active (idOf P) h x

def IsExit (h : Nat) (P : Obj hM X) (x : Num M) := b.O.exit (idOf P) h x

noncomputable def value (d : 0 < w) (P : Obj hM X) :=
  b.print d 0 (tape P) (idOf P)

def LE (d : 0 < w) (P Q : Obj hM X) :=
  (lex (order hM X)).le (b.value d P) (b.value d Q)

theorem focusDef (a : SetExpr X U) (c : NumExpr X f) :
    SetExpr X (fun v => b.focus (U v) (f v)) := by
  unfold focus site idOf tape Ops.point
  repeat' first | apply BinaryFn.expr b.link.join | apply Unary.expr b.link.one | pair_rule

theorem valueDef (d : 0 < w) : Action (b.value d) := by
  intro _ _
  unfold value tape idOf
  apply b.printDef <;> repeat' pair_rule

theorem leDef (d : 0 < w) : Binary (b.LE d) := by
  intro _ _ _ _
  apply (lex (order hM X)).defn <;> apply b.valueDef <;> assumption

theorem hasTapeDef : Query b.HasTape := by
  intro _ _
  unfold HasTape idOf tape Tape.count Ops.floor
  repeat' first | apply Tape.goodDef | apply lenDef | apply Unary.expr b.link.one | apply Unary.expr b.link.two | pair_rule

end Arithmetic.Board
#print axioms Arithmetic.Board.focusDef
#print axioms Arithmetic.Board.leDef
#print axioms Arithmetic.Board.hasTapeDef

end IHMS2.Internal.Chart
