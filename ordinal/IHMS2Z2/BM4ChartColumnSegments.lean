import IHMS2Z2.BM4ChartPieceComparison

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

noncomputable def colStart (w : Nat) (i : Num M) := times i (numeral M w)

section
include b

theorem colStep (h : Nat) : ∀ i j : Num M,
    plus (colStart w i) (pos w h j) = pos w h (plus i j) := by
  apply transfer (p := ∀ i j : Nat, i*w+(j*w+h)=(i+j)*w+h) b.ambientArithmetic
  · unfold colStart pos
    repeat' numeric_rule
  intro x y
  rw [Nat.add_mul,Nat.add_assoc]

theorem colSum : ∀ i j : Num M,
    colStart w (plus i j) = plus (colStart w i) (colStart w j) := by
  apply transfer (p := ∀ i j : Nat, (i+j)*w=i*w+j*w) b.ambientArithmetic
  · unfold colStart
    repeat' numeric_rule
  exact fun i j => Nat.add_mul i j w

theorem colBound : ∀ i j : Num M, below i (succ j) →
    below (colStart w i) (succ (colStart w j)) := by
  apply transfer (p := ∀ i j : Nat, i < j.succ → i*w < (j*w).succ) b.ambientArithmetic
  · unfold colStart
    repeat' numeric_rule
  exact fun _ _ u => Nat.lt_succ_of_le (Nat.mul_le_mul_right w (Nat.le_of_lt_succ u))

theorem colBack : ∀ i j : Num M, below (colStart w i) (colStart w j) → below i j := by
  apply transfer (p := ∀ i j : Nat, i*w<j*w → i<j) b.ambientArithmetic
  · unfold colStart
    repeat' numeric_rule
  exact fun i j l => Nat.lt_of_not_ge (fun u => Nat.not_le_of_lt l (Nat.mul_le_mul_right w u))

theorem colOne : colStart (M:=M) w (numeral M 1) = numeral M w := by
  apply transfer (p := 1*w = w) b.ambientArithmetic
  · unfold colStart
    exact ((Twin.lit 1).mul (Twin.lit w)).eq (Twin.lit w)
  exact Nat.one_mul _

theorem colZero : colStart w (zero M) = zero M := by
  apply transfer (p := 0*w = 0) b.ambientArithmetic
  · unfold colStart
    exact ((Twin.lit 0).mul (Twin.lit w)).eq (Twin.lit 0)
  exact Nat.zero_mul _

end

theorem focusLength (d : 0 < w) (P : Obj hM X) (x : Num M) :
    len (b.value d (b.focus P x)) = colStart w (b.O.span (idOf P) x) := by
  rw [b.valueLength,id_focus,Ops.length,Ops.mass,focusRoot,Ops.span,focusLayout,b.litAmbient]
  rfl

theorem offsetGlyph (d : 0 < w) (P : Obj hM X) (i k : Num M) :
    item (b.value d P) (plus (colStart w i) k) =
    item (b.value d (b.focus P (plus (b.O.root (idOf P)) i))) k := by
  obtain ⟨j,u,y,rfl⟩ := b.splitPos d k
  unfold value print
  rw [Tape.look,Tape.look,id_focus,tape_focus,b.colStep]
  apply congrArg (render _)
  apply b.equalDigit d u
  rw [b.focusRoot,b.focusCell,plusGroup hM]

end Arithmetic.Board
#print axioms Arithmetic.Board.colStep
#print axioms Arithmetic.Board.colSum
#print axioms Arithmetic.Board.colBound
#print axioms Arithmetic.Board.colBack
#print axioms Arithmetic.Board.focusLength
#print axioms Arithmetic.Board.offsetGlyph

end IHMS2.Internal.Chart
