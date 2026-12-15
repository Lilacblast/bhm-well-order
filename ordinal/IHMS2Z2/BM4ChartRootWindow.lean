import IHMS2Z2.BM4ChartPhysicalPromotion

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


theorem room (h) : ∀ p i, b.ok (b.O.geo h p) → b.O.lt i (b.O.lit w) →
    b.O.lt i (b.O.length w p) := by
  have t : ∀ p i, b.code (K.ops.geo h p) → K.ops.lt i (K.ops.lit w) →
      K.ops.lt i (K.ops.length w p) := by
    intro p i k l
    obtain ⟨g,f⟩ := b.geom _ _ k
    have j : 0 < K.ops.mass p := f.mass (g.active.lower g.low)
    have e := Nat.mul_le_mul_right w j
    rw [Nat.one_mul] at e
    exact Nat.lt_of_lt_of_le l e
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 2 h Value.top.up))
  apply Law.imp (e.lt.app Value.top (e.lit w))
  exact e.lt.app Value.top (e.length w Value.top.up)

noncomputable def colors (d : 0 < w) :=
  rootColors (order hM X) (Letter.bounded hM X) (numeral M w) (b.valueDef d)

theorem drops (d : 0 < w) (C : Obj hM X → Prop) : (b.colors d).Drops (b.LE d) C :=
  rootDrops _ _ _ (b.valueDef d) C

/-- A BHM return fixes the prefix through row h. The panel at the bottom
    still uses the entire root column via colors. -/
noncomputable def shade (d : 0 < w) (h : Nat) :=
  rootColors (order hM X) (Letter.bounded hM X) (numeral M (min w (h+1))) (b.valueDef d)

theorem shadeDrops (d : 0 < w) (h : Nat) (C : Obj hM X → Prop) :
    (b.shade d h).Drops (b.LE d) C := rootDrops _ _ _ (b.valueDef d) C

include b in
theorem fullSlot (l : below i (numeral M (min w (h+1)))) :
    below i (numeral M w) := by
  rcases Nat.eq_or_lt_of_le (Nat.min_le_left w (h+1)) with e|e
  · rwa [e] at l
  exact below_trans hM l
    (transfer (p := min w (h+1) < w) b.ambientArithmetic ((Twin.lit _).lt (Twin.lit _)) e)

theorem valueLength (d : 0 < w) (P : Obj hM X) :
    len (b.value d P) = b.O.length w (idOf P) := by rw [value,print,Tape.size,lineLen]

theorem firstColumn (d : 0 < w) (t : b.Geom h P) (l : below i (numeral M w)) :
    below i (len (b.value d P)) := by
  rw [b.valueLength]
  apply b.room _ _ i t.2
  rw [b.litAmbient]
  exact l

theorem rootTie (t : b.Geom h P) (e : (b.colors d).tag P = (b.colors d).tag Q)
    (l : below i (numeral M w)) :
    (order hM X).Tie (item (b.value d P) i) (item (b.value d Q) i) := by
  have m := (rootEq _ _ _ (b.valueDef d) _ _).mp e i l
  have g := m.1 (b.firstColumn d t l)
  exact ⟨g.2,(m.2 g.1).2⟩

theorem shadeTie (t : b.Geom h P) (e : (b.shade d h).tag P = (b.shade d h).tag Q)
    (l : below i (numeral M (min w (h+1)))) :
    (order hM X).Tie (item (b.value d P) i) (item (b.value d Q) i) := by
  have m := (rootEq _ _ _ (b.valueDef d) _ _).mp e i l
  have g := m.1 (b.firstColumn d t (b.fullSlot l))
  exact ⟨g.2,(m.2 g.1).2⟩

theorem loadEq (t : b.Geom h P) (e : (b.shade d h).tag P = (b.shade d h).tag Q)
    (l : h < w) (a : b.O.plain (idOf P) (b.O.lit h) (b.O.root (idOf P)))
    (c : b.O.plain (idOf Q) (b.O.lit h) (b.O.root (idOf Q))) :
    b.O.load (idOf P) (b.O.lit h) (b.O.root (idOf P)) =
    b.O.load (idOf Q) (b.O.lit h) (b.O.root (idOf Q)) := by
  have v : below (numeral M h) (numeral M (min w (h+1))) :=
    transfer (p := h < min w (h+1)) b.ambientArithmetic ((Twin.lit _).lt (Twin.lit _)) (by omega)
  have y := ((tie ..).mp (b.shadeTie t e v)).2.2
  rw [← b.posZero w h,value,value,print,print,Tape.look,Tape.look,
    b.plainBase d l a,b.plainBase d l c,numRender,numRender,num,num,payload_field,payload_field] at y
  exact y

end Arithmetic.Board
#print axioms Arithmetic.Board.room
#print axioms Arithmetic.Board.drops
#print axioms Arithmetic.Board.rootTie
#print axioms Arithmetic.Board.loadEq

end IHMS2.Internal.Chart
