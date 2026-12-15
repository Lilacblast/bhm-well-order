import IHMS2Z2.BM4ChartSiblingSegments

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

theorem valueDigit (d : 0 < w) (p : b.O.plain (idOf P) (b.O.lit 0)
    (plus (b.O.root (idOf P)) i)) :
    item (b.value d P) (colStart w i) =
      num hM X (b.O.load (idOf P) (b.O.lit 0) (plus (b.O.root (idOf P)) i)) := by
  have e : pos w 0 i = colStart w i := b.addZero _
  unfold value print
  rw [Tape.look,← e,b.plainDigit d d p,numRender]

theorem atStart (d : 0 < w) (g : b.Geom 1 P) (t : b.PanelAt P c)
    (h : ¬ below (b.O.one c) i) (l : below (b.startAt c i) (len (b.value d P))) :
    item (b.value d P) (b.startAt c i) = num hM X (b.O.lit 1) := by
  have u : below i (b.O.one c) := by
    rcases below_trichotomy hM i (b.O.one c) with u|u|u
    · exact u
    · rw [u,b.atLast d t] at l
      exact (below_irrefl hM _ l).elim
    exact (h u).elim
  have a := b.kidFields _ _ g.2 (t.2.2 i u).1
  exact (b.valueDigit d (i:=b.O.offset c i) a.1).trans
    (congrArg (num hM X) a.2.1)

theorem insidePiece (d : 0 < w) (g : b.Geom 1 P) (t : b.PanelAt P c)
    (l : below i (b.O.one c)) (a : below (zero M) j)
    (m : below j (b.O.span (idOf P) (b.O.childAt (idOf P) c i))) :
    (order hM X).Lt (num hM X (b.O.lit 1))
      (item (b.value d P) (plus (b.startAt c i) (colStart w j))) := by
  have e := (b.kidFields _ _ g.2 (t.2.2 i l).1).2.2.2 j a m
  have r : plus (b.O.root (idOf P)) (plus (b.O.offset c i) j) =
      b.O.add (b.O.childAt (idOf P) c i) j := (plusGroup hM _ _ _).symm
  have s : b.O.plain (idOf P) (b.O.lit 0)
      (plus (b.O.root (idOf P)) (plus (b.O.offset c i) j)) := by rw [r];exact e.1
  rw [startAt,← b.colSum,b.valueDigit d s,r]
  exact numLT hM X e.2

theorem atBorder (d : 0 < w) (g : b.Geom 1 P) (u : b.Geom 1 Q)
    (t : b.PanelAt P c) (v : b.PanelAt Q e)
    (l : below i (b.O.one c)) (r : below i (b.O.one e)) :
    Border (order hM X) (b.value d P) (b.value d Q) (b.startAt c i) (b.startAt e i)
      (b.value d (b.pieceAt P c i)) (b.value d (b.pieceAt Q e i)) := by
  intro f o
  rw [←b.atNext d t l] at o ⊢
  rw [b.atStart d g t (fun h => below_irrefl hM _ (below_trans hM l ((DiagramColumns.below_succ hM _ _).mp h |>.resolve_right (below_ne hM l).symm))) o]
  unfold pieceAt at f ⊢
  rw [b.focusLength,b.focusLength] at f
  rw [b.focusLength]
  exact b.insidePiece d u v r (b.kidFields _ _ g.2 (t.2.2 i l).1).2.2.1 (b.colBack _ _ f)

end Arithmetic.Board
#print axioms Arithmetic.Board.valueDigit
#print axioms Arithmetic.Board.atStart
#print axioms Arithmetic.Board.insidePiece
#print axioms Arithmetic.Board.atBorder

end IHMS2.Internal.Chart
