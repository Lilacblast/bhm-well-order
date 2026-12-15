import IHMS2Z2.BM4ChartSiblingBorder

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

/-- The panel may have nonstandardly many children. Only numeric induction
    with the two printed words as parameters is needed. -/
theorem parentSign (g : b.Geom 1 P) (u : b.Geom 1 Q)
    (t : b.PanelAt P c) (v : b.PanelAt Q e)
    (a : (b.colors d).tag P = (b.colors d).tag Q)
    (z : ∀ i, below i (b.O.one c) → below i (b.O.one e) ∧
      b.LE d (b.pieceAt P c i) (b.pieceAt Q e i)) : b.LE d P Q := by
  apply Classical.byContradiction
  intro neg
  let go := fun i => below i (succ (b.O.one c)) →
    ¬ After (order hM X) (b.value d P) (b.value d Q) (b.startAt c i) (b.startAt e i)
  have r : Closed hM X go := by
    unfold Closed go
    repeat' first | apply afterDef | apply b.startAtDef | code_rule
  have stop : go (b.O.one c) := by
    refine r.ambient.ind hM ?_ ?_ _
    · intro _ y
      rw [b.atFirst t,b.atFirst v] at y
      apply neg
      apply After.beginning _ b.addZero _ y
      intro i l _
      exact ⟨b.firstColumn d u l,(b.rootTie g a l).1⟩
    intro i ih l f
    have h := (b.nextLT ..).mp l
    obtain ⟨k,x⟩ := z i h
    apply ih ((DiagramColumns.below_succ hM _ _).mpr (.inl h))
    rw [b.atNext d t h,b.atNext d v k] at f
    exact After.prepend _ b.addZero (b.atPiece d t h) (b.atPiece d v k)
      x (b.atBorder d g u t v h k) f
  exact stop (self_succ hM _) (After.endAt _ b.addZero (b.atLast d t))

end Arithmetic.Board
#print axioms Arithmetic.Board.parentSign

end IHMS2.Internal.Chart
