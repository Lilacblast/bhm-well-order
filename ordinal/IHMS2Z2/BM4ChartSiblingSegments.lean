import IHMS2Z2.BM4ChartColumnSegments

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

variable {h u : Nat} {D E Y Z : Obj hM X}


variable {d : 0 < w}

open Grid
variable {c e : Num M}

def PanelAt (P : Obj hM X) (c : Num M) := b.O.panel (idOf P) c

noncomputable def startAt (c i : Num M) := colStart w (b.O.offset c i)

noncomputable def pieceAt (P : Obj hM X) (c i : Num M) :=
  b.focus P (b.O.childAt (idOf P) c i)

theorem hasPanel (g : b.Geom 1 P) : ∃ c, b.PanelAt P c := b.panels _ g.2

theorem panelDef (a : SetExpr X U) (l : NumExpr X f) :
    Form X (fun v => b.PanelAt (U v) (f v)) := by
  unfold PanelAt idOf
  apply Rel2.form (u := fun t => read (left (U t))) (v:=f) (s:=b.O.panel)
    b.link.panel <;> repeat' pair_rule

theorem startAtDef (a : NumExpr X f) (l : NumExpr X g) :
    NumExpr X (fun v => b.startAt (f v) (g v)) := by
  unfold startAt colStart Ops.offset
  repeat' board_rule b

variable {g' : OrdType hM → Num M}
theorem pieceAtDef (a : SetExpr X U) (e : NumExpr X f) (l : NumExpr X g') :
    SetExpr X (fun v => b.pieceAt (U v) (f v) (g' v)) := by
  unfold pieceAt Ops.childAt Ops.root Ops.offset idOf
  apply b.focusDef
  · exact a
  repeat' board_rule b

theorem atFirst (t : b.PanelAt P c) : b.startAt c (zero M) = numeral M w := by
  have e : b.O.offset c (zero M) = b.O.lit 1 := t.1
  rw [startAt,e,b.litAmbient,b.colOne]

theorem atLast (d : 0 < w) (t : b.PanelAt P c) :
    b.startAt c (b.O.one c) = len (b.value d P) := by
  rw [startAt,t.2.1,b.valueLength,Ops.length,b.litAmbient]
  rfl

theorem atNext (d : 0 < w) (t : b.PanelAt P c) (l : below i (b.O.one c)) :
    b.startAt c (succ i) = plus (b.startAt c i) (len (b.value d (b.pieceAt P c i))) := by
  have k : b.O.offset c (succ i) =
      plus (b.O.offset c i) (b.O.span (idOf P) (b.O.childAt (idOf P) c i)) :=
    (t.2.2 i l).2.1
  unfold pieceAt startAt
  rw [b.focusLength,k,b.colSum]

theorem atPiece (d : 0 < w) (t : b.PanelAt P c) (l : below i (b.O.one c)) :
    Piece (b.value d P) (b.startAt c i) (b.value d (b.pieceAt P c i)) := by
  refine ⟨?_,fun j _ => b.offsetGlyph d P (b.O.offset c i) j⟩
  intro j h
  have a := (DiagramPairing.below_add_left_iff hM (b.startAt c i) _ _).mpr h
  change below (plus (b.startAt c i) j)
    (plus (b.startAt c i) (len (b.value d (b.pieceAt P c i)))) at a
  rw [←b.atNext d t l] at a
  have u : below (b.startAt c (succ i)) (succ (len (b.value d P))) := by
    rw [b.valueLength,Ops.length,b.litAmbient]
    exact b.colBound _ _ (t.2.2 i l).2.2.1
  rcases (DiagramColumns.below_succ hM _ _).mp u with u|u
  · exact below_trans hM a u
  exact u ▸ a

end Arithmetic.Board
#print axioms Arithmetic.Board.panelDef
#print axioms Arithmetic.Board.startAtDef
#print axioms Arithmetic.Board.pieceAtDef
#print axioms Arithmetic.Board.atPiece

end IHMS2.Internal.Chart
