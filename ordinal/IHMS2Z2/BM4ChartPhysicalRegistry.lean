import IHMS2Z2.BM4ChartSiteQueries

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

def NewAt (h : Nat) (P : Obj hM X) (x : Num M) :=
  b.IsExit h P x ∧ b.O.plain (idOf P) (b.O.lit h) x ∧
  ¬ b.O.rises (idOf P) h (b.O.root (idOf P)) x

def Fresh (h : Nat) (P Q : Obj hM X) :=
  ∃ x, b.NewAt h P x ∧ Q = b.focus P x

def Old (h : Nat) (P R : Obj hM X) :=
  ∃ x i q : Num M, b.IsExit h P x ∧ b.O.flag (idOf P) (b.O.lit h) x = succ i ∧
    b.O.bare h (b.O.point (idOf P) x) q ∧
    R = couple (Tape.slot (tape P) i) (site q (tape P))

theorem newAtDef (h : Nat) (a : SetExpr X U) (l : NumExpr X f) :
    Form X (fun v => b.NewAt h (U v) (f v)) := by
  unfold NewAt
  apply Scheme.and (b.isExitDef h a l)
  unfold Ops.plain Ops.rises Ops.smaller Ops.flag Ops.cell Ops.data Ops.root idOf
  repeat' board_rule b

theorem freshDef (h : Nat) : Binary (b.Fresh h) := by
  intro _ _ _ _
  unfold Fresh
  repeat' first | apply b.newAtDef | apply b.focusDef | pair_rule

theorem oldDef (h : Nat) : Binary (b.Old h) := by
  intro _ _ _ _
  unfold Old
  apply Form.exN
  apply Form.exN
  apply Form.exN
  apply Scheme.and
  · apply b.isExitDef <;> repeat' pair_rule
  apply Scheme.and
  · unfold Ops.flag Ops.cell Ops.data idOf
    repeat' board_rule b
  apply Scheme.and
  · apply Rel2.form (s := b.O.bare h) (b.link.bare h)
    · unfold Ops.point idOf
      repeat' board_rule b
    code_solve
  unfold site Tape.slot tape
  repeat' pair_rule

/-- Level i reads at physical height i+1. The previous payments use their
    original bare sites, with the whole tape of the source. -/
noncomputable def registry (d : 0 < w) : Registry hM X where
  le := b.LE d
  leDef := b.leDef d
  geo i := b.Geom (i+1)
  geoDef i := b.geomDef (i+1)
  proj i := b.Projects (i+1)
  projDef i := b.projectDef (i+1)
  old i := b.Old (i+1)
  oldDef i := b.oldDef (i+1)
  fresh i := b.Fresh (i+1)
  freshDef i := b.freshDef (i+1)

end Arithmetic.Board
#print axioms Arithmetic.Board.newAtDef
#print axioms Arithmetic.Board.oldDef
#print axioms Arithmetic.Board.registry

end IHMS2.Internal.Chart
