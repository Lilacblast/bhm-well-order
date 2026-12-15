import IHMS2Z2.BM4ChartGridPaths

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


theorem equalDigit (d : 0 < w) (u : h < w)
    (z : b.O.cell p (b.O.lit h) (plus (b.O.root p) x) =
      b.O.cell q (b.O.lit h) (plus (b.O.root q) y)) :
    item (b.line d 0 p) (pos w h x) = item (b.line d 0 q) (pos w h y) := by
  rcases b.flagCases (b.O.flag p (b.O.lit h) (plus (b.O.root p) x)) with e|⟨k,e⟩
  · have g : b.O.plain p (b.O.lit h) (plus (b.O.root p) x) := e
    have f : b.O.plain q (b.O.lit h) (plus (b.O.root q) y) := by
      unfold Ops.plain Ops.flag
      rw [←z]
      exact e
    rw [b.plainDigit d u g,b.plainDigit d u f,Ops.load,Ops.load,z]
  have f : b.O.flag q (b.O.lit h) (plus (b.O.root q) y) = succ k := by
    unfold Ops.flag
    rw [←z]
    exact e
  rw [b.markDigit d u e,b.markDigit d u f,Ops.load,Ops.load,z]

theorem shiftedCell (d : 0 < w) (u : h < w) (a : b.O.stock p)
    (g : b.O.shift (b.O.floor p) n
      (b.O.cell p (b.O.lit h) (plus (b.O.root p) x))
      (b.O.cell q (b.O.lit h) (plus (b.O.root q) x))) :
    Letter.Change hM X n (b.O.floor p) (item (b.line d 0 p) (pos w h x))
      (item (b.line d 0 q) (pos w h x)) := by
  rcases g with ⟨f,e⟩|⟨f,e⟩
  · rcases b.flagCases (b.O.flag p (b.O.lit h) (plus (b.O.root p) x)) with z|⟨i,z⟩
    · exact (f z).elim
    rw [b.equalDigit d u e,b.markDigit d u z]
    exact .old _ _ (a _ _ i z)
  have m : b.O.plain p (b.O.lit h) (plus (b.O.root p) x) := f
  rw [b.plainDigit d u m]
  rcases e with ⟨l,v⟩|⟨l,t,k⟩
  · have r : b.O.flag q (b.O.lit h) (plus (b.O.root q) x) = succ (b.O.floor p) := by
      unfold Ops.flag
      rw [v]
      exact b.fstJoin _ _
    rw [b.markDigit d u r,Ops.load,Ops.load,v,b.sndJoin]
    exact .freeze _ (Classical.byContradiction fun a => l ((diffLE hM _ _).mp a))
  have r : b.O.plain q (b.O.lit h) (plus (b.O.root q) x) := t
  rw [b.plainDigit d u r,Ops.load,Ops.load,←k]
  exact .keep _ (by rw [show plus n _ = _ from k]; exact l)

theorem baseAction (d : 0 < w) (u : h < w) (a : b.O.lift h p q) :
    item (b.line d 0 p) (pos w h (zero M)) = num hM X (b.O.load p (b.O.lit h) (b.O.root p)) ∧
    item (b.line d 0 q) (pos w h (zero M)) = num hM X (zero M) := by
  refine ⟨b.plainBase d u a.2.2.1,?_⟩
  have z := a.2.2.2.1
  rw [a.1.2.1] at z
  have t : b.O.plain q (b.O.lit h) (b.O.root q) := by
    unfold Ops.plain Ops.flag
    rw [z]
    exact b.fstJoin _ _
  rw [b.plainBase d u t,Ops.load,z,b.sndJoin]
  rfl

end Arithmetic.Board
#print axioms Arithmetic.Board.equalDigit
#print axioms Arithmetic.Board.shiftedCell
#print axioms Arithmetic.Board.baseAction

end IHMS2.Internal.Chart
