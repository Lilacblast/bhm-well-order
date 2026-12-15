import IHMS2Z2.BM4ChartPhysicalIndex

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


include b in
theorem flagCases (x : Num M) : x = zero M ∨ ∃ n, x = succ n := by
  rcases below_trichotomy hM x (zero M) with e|e|⟨k,p⟩
  · exact (DiagramColumns.below_zero hM x e).elim
  · exact .inl e
  exact .inr ⟨k,p.symm.trans (b.zeroPlus _)⟩

theorem digit (d : 0 < w) (u : h < w)
    (e : b.O.draw (b.O.cell p (b.O.lit h) (plus (b.O.root p) i)) y) :
    item (b.line d 0 p) (pos w h i) = b.glyph y := by
  rw [lineItem]
  apply congrArg b.glyph
  apply (b.atPos d _ _ _ _).mp
  have t : b.O.lt (b.O.lit h) (b.O.lit w) :=
    transfer (p := h < w) b.trueNat ((Twin.lit h).lt (Twin.lit w)) u
  refine ⟨_,_,t,(b.addrPos w h i).symm,.inl ⟨?_,e⟩⟩
  exact DiagramColumns.below_zero hM _

theorem plainDigit (d : 0 < w) (u : h < w)
    (e : b.O.plain p (b.O.lit h) (plus (b.O.root p) i)) :
    item (b.line d 0 p) (pos w h i) =
      num hM X (b.O.load p (b.O.lit h) (plus (b.O.root p) i)) :=
  (b.digit d u (y := b.O.sym 2 (zero M) _) (.inl ⟨e,rfl⟩)).trans (b.glyphNumber _)

theorem markDigit (d : 0 < w) (u : h < w)
    (e : b.O.flag p (b.O.lit h) (plus (b.O.root p) i) = succ n) :
    item (b.line d 0 p) (pos w h i) =
      ticket hM X n (b.O.load p (b.O.lit h) (plus (b.O.root p) i)) :=
  (b.digit d u (y := b.O.sym 0 n _) (.inr ⟨n,e,rfl⟩)).trans (b.glyphTag _ _)

theorem plainBase (d : 0 < w) (u : h < w)
    (e : b.O.plain p (b.O.lit h) (b.O.root p)) :
    item (b.line d 0 p) (pos w h (zero M)) = num hM X (b.O.load p (b.O.lit h) (b.O.root p)) := by
  have t := b.plainDigit d u (p:=p) (i:=zero M) (by rw [b.addZero]; exact e)
  rw [b.addZero] at t
  exact t

open scoped Classical
noncomputable def gridHeight (p : Num M) (h : Nat) (x : Num M) : Num M :=
  if b.O.plain p (b.O.lit h) x then succ (b.O.load p (b.O.lit h) x) else zero M

theorem gridValue (d : 0 < w) (u : h < w) (p i) :
    Grid.height w (b.line d 0 p) h i = b.gridHeight p h (plus (b.O.root p) i) := by
  unfold height gridHeight
  rcases b.flagCases (b.O.flag p (b.O.lit h) (plus (b.O.root p) i)) with e|⟨k,e⟩
  · have t : b.O.plain p (b.O.lit h) (plus (b.O.root p) i) := e
    have y := below_ne hM (below_trans hM (self_succ hM (zero M)) (self_succ hM _))
    simp only [if_pos t,b.plainDigit d u t,key,num,kind_field,payload_field,if_neg y.symm]
  have t : ¬ b.O.plain p (b.O.lit h) (plus (b.O.root p) i) := by
    intro t
    apply DiagramColumns.below_zero hM k
    rw [show zero M = succ k from Eq.trans (Eq.symm t) e]
    exact self_succ hM k
  simp only [if_neg t,b.markDigit d u e,key,ticket,mark,kind_field,if_true]

end Arithmetic.Board
#print axioms Arithmetic.Board.plainDigit
#print axioms Arithmetic.Board.markDigit
#print axioms Arithmetic.Board.plainBase
#print axioms Arithmetic.Board.gridValue

end IHMS2.Internal.Chart
