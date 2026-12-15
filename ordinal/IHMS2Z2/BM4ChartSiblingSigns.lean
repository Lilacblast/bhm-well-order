import IHMS2Z2.BM4ChartParentSign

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

theorem pieceBegin (d : 0 < w) (g : b.Geom 1 P) (t : b.PanelAt P c)
    (l : below i (b.O.one c)) : b.Begin (b.pieceAt P c i) :=
  b.beginAt g d (t.2.2 i l).1.1

theorem pieceLoad (g : b.Geom 1 P) (t : b.PanelAt P c) (l : below i (b.O.one c)) :
    b.O.load (idOf (b.pieceAt P c i)) (b.O.lit 0)
      (b.O.root (idOf (b.pieceAt P c i))) = b.O.lit 1 := by
  rw [pieceAt,id_focus,focusRoot,Ops.load,focusCell]
  exact (b.kidFields _ _ g.2 (t.2.2 i l).1).2.1

theorem pieceSorted (d : 0 < w) (g : b.Geom 1 P) (t : b.PanelAt P c)
    (l : below i j) (r : below j (b.O.one c)) :
    b.LE d (b.pieceAt P c j) (b.pieceAt P c i) := by
  have k := (t.2.2 j r).2.2.2 i l
  have u := below_trans hM l r
  have z : b.O.lt (b.O.childAt (idOf P) c i) (b.O.childAt (idOf P) c j) :=
    (DiagramPairing.below_add_left_iff hM _ _ _).mpr k
  have a := b.pieceBegin d g t r
  have f := b.pieceBegin d g t u
  have m := b.typed (d:=d) 0 (b.startStock _ a.2) a.1.2
  have n := b.typed (d:=d) 0 (b.startStock _ f.2) f.1.2
  simp only [pieceAt,id_focus,tape_focus] at m n
  unfold LE value
  simp only [pieceAt,id_focus,tape_focus]
  apply (b.printLE d (Tape.Prefix.self _) (Tape.Prefix.self _) g.1.1 m n).mpr
  exact b.kidOrder d _ _ _ g.2 (t.2.2 i u).1 (t.2.2 j r).1 z

theorem pieceLift (d : 0 < w) (g : b.Geom 1 P) (k : b.Geom 1 Q)
    (t : b.PanelAt P c) (v : b.PanelAt Q e)
    (l : below i (b.O.one c)) (r : below j (b.O.one e))
    (s : b.RaisedTo 0 A B (b.pieceAt P c i) Y)
    (u : b.RaisedTo 0 A B (b.pieceAt Q e j) Z)
    (a : Before (Tape.bound (tape P)) (left A)) (o : Before (Tape.bound (tape Q)) (left A)) :
    b.LE d (b.pieceAt P c i) (b.pieceAt Q e j) ↔ b.LE d Y Z :=
  b.firstEmbedding d (b.pieceBegin d g t l) (b.pieceBegin d k v r)
    ((b.pieceLoad g t l).trans (b.pieceLoad k v r).symm) s u
    (by rw [pieceAt,tape_focus]; exact a) (by rw [pieceAt,tape_focus]; exact o)

end Arithmetic.Board
#print axioms Arithmetic.Board.pieceBegin
#print axioms Arithmetic.Board.pieceLoad
#print axioms Arithmetic.Board.pieceSorted
#print axioms Arithmetic.Board.pieceLift

end IHMS2.Internal.Chart
