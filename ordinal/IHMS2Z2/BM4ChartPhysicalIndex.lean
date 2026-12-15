import IHMS2Z2.BM4ChartActualClosure
import IHMS2Z2.BM4ChartArithmeticTransfer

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
theorem ambientArithmetic : TrueArithmetic M :=
  fun φ t => ((Sync.empty hM X).arithmetic φ t.1).mp (b.trueNat φ t)

theorem litAmbient (h : Nat) : b.O.lit h = numeral M h := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (succ (M:=M)) ih

theorem smallLit (hM : Theory.Models M Z2) (h) (u : below i (numeral M h)) : ∃ r, r < h ∧ i = numeral M r := by
  induction h with
  | zero => exact False.elim (DiagramColumns.below_zero hM _ u)
  | succ h ih =>
    rcases (DiagramColumns.below_succ hM i (numeral M h)).mp u with v|e
    · obtain ⟨r,l,t⟩ := ih v
      exact ⟨r,Nat.lt_succ_of_lt l,t⟩
    exact ⟨h,Nat.lt_succ_self _,e⟩

include b

theorem splitPos (d : 0 < w) (n : Num M) : ∃ j, j < w ∧ ∃ i, n = pos w j i := by
  have a : ∀ n : Num M, ∃ j i, below j (numeral M w) ∧ n = plus (times i (numeral M w)) j := by
    apply transfer (p := ∀ n : Nat, ∃ j i, j < w ∧ n = i*w+j) b.ambientArithmetic
    · repeat' numeric_rule
    intro n
    exact ⟨_,n/w,Nat.mod_lt n d,by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]⟩
  obtain ⟨j,i,l,e⟩ := a n
  obtain ⟨r,u,rfl⟩ := smallLit hM _ l
  exact ⟨r,u,i,e⟩

theorem zeroPlus : ∀ x : Num M, plus (zero M) x = x := by
  apply transfer (p := ∀ x : Nat, 0+x=x) b.ambientArithmetic
  · repeat' numeric_rule
  exact Nat.zero_add

theorem addZero : ∀ x : Num M, plus x (zero M) = x := by
  apply transfer (p := ∀ x : Nat, x+0=x) b.ambientArithmetic
  · exact Law.all ((Twin.top.plus (Twin.lit 0)).eq Twin.top)
  exact Nat.add_zero

theorem plusSame : ∀ x y : Num M, plus x y = plus y x := by
  apply transfer (p := ∀ x y : Nat, x+y=y+x) b.ambientArithmetic
  · repeat' numeric_rule
  exact Nat.add_comm

theorem addrPos (w h : Nat) (i : Num M) : b.O.addr w (b.O.lit h) i = pos w h i := by
  unfold Ops.addr
  rw [b.litAmbient,b.litAmbient]
  exact b.plusSame _ _

theorem posZero (w h : Nat) : pos w h (zero M) = numeral M h := by
  apply transfer (p := 0*w+h=h) b.ambientArithmetic
  · unfold pos
    repeat' numeric_rule
  simp

end Arithmetic.Board
#print axioms Arithmetic.Board.ambientArithmetic
#print axioms Arithmetic.Board.splitPos
#print axioms Arithmetic.Board.addrPos
#print axioms Arithmetic.Board.posZero

end IHMS2.Internal.Chart
