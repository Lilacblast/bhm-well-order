import IHMS2Z2.BM4ChartRootWindow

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
variable {r : Nat}


/-- A lift is allowed to choose any physical table satisfying the arithmetic
    clauses. The logical stamp and the new bound are shared parameters. -/
def RaisedTo (h : Nat) (A B P Q : Obj hM X) :=
  b.O.lift h (idOf P) (idOf Q) ∧ tape Q = Tape.push (tape P) A B

theorem raisedDef (h : Nat) (A B : Obj hM X) : Binary (b.RaisedTo h A B) := by
  intro _ _ _ _
  unfold RaisedTo idOf tape
  apply Scheme.and
  · apply Rel2.form (s := b.O.lift h) (b.link.lift h) <;> repeat' pair_rule
  repeat' first | apply Tape.pushDef | pair_rule

theorem liftOrder (d : 0 < w) (l : h < w)
    (g : b.HasTape P) (k : b.HasTape Q)
    (p : b.O.stock (idOf P)) (q : b.O.stock (idOf Q))
    (e : b.O.load (idOf P) (b.O.lit h) (b.O.root (idOf P)) =
         b.O.load (idOf Q) (b.O.lit h) (b.O.root (idOf Q)))
    (r : b.RaisedTo h A B P Y) (s : b.RaisedTo h A B Q Z)
    (v : Before (Tape.bound (tape P)) (left A))
    (u : Before (Tape.bound (tape Q)) (left A)) :
    b.LE d P Q ↔ b.LE d Y Z := by
  have t := b.promoted d l r.1 p g.1 g.2
  have f := b.promoted d l s.1 q k.1 k.2
  rw [e] at t
  unfold LE value print
  rw [r.2,s.2]
  exact Grid.promotedOrder b.ambientArithmetic l t f v u

theorem levelEmbedding (l : h+1 < w)
    (g : (b.registry d).Level h P) (k : (b.registry d).Level h Q)
    (e : (b.shade d (h+1)).tag P = (b.shade d (h+1)).tag Q)
    (r : b.RaisedTo (h+1) A B P Y) (s : b.RaisedTo (h+1) A B Q Z)
    (v : Before (Tape.bound (tape P)) (left A))
    (u : Before (Tape.bound (tape Q)) (left A)) :
    b.LE d P Q ↔ b.LE d Y Z := by
  have p : b.Geom (h+1) P := g.1
  have q : b.Geom (h+1) Q := k.1
  exact b.liftOrder d l p.1 q.1 (b.siteStock _ _ p.2) (b.siteStock _ _ q.2)
    (b.loadEq p e l r.1.2.2.1 s.1.2.2.1) r s v u

theorem firstEmbedding (d : 0 < w) (g : b.Begin P) (k : b.Begin Q)
    (e : b.O.load (idOf P) (b.O.lit 0) (b.O.root (idOf P)) =
         b.O.load (idOf Q) (b.O.lit 0) (b.O.root (idOf Q)))
    (r : b.RaisedTo 0 A B P Y) (s : b.RaisedTo 0 A B Q Z)
    (v : Before (Tape.bound (tape P)) (left A))
    (u : Before (Tape.bound (tape Q)) (left A)) :
    b.LE d P Q ↔ b.LE d Y Z :=
  b.liftOrder d d g.1 k.1 (b.startStock _ g.2) (b.startStock _ k.2) e r s v u

end Arithmetic.Board
#print axioms Arithmetic.Board.raisedDef
#print axioms Arithmetic.Board.liftOrder
#print axioms Arithmetic.Board.levelEmbedding
#print axioms Arithmetic.Board.firstEmbedding

end IHMS2.Internal.Chart
