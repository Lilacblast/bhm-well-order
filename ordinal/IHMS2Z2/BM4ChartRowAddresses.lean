import IHMS2Z2.BM4ChartNumeralTransfer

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

variable {a b c d e f x y z u v w : OrdType hM}

open OP Machine
variable {X : Real M}

namespace Inner

variable {i j k : OrdType hM → OrdType hM} {f g : OrdType hM → Num M}
variable {p r : OrdType hM → Prop}

variable {U V W : OrdType hM → SetOf hM X}

variable {R S T : SetOf hM X}

variable {L : Num M → SetOf hM X → SetOf hM X → Prop}
variable {i' j' n m : Num M}
open DiagramColumns (below_succ below_zero)

variable {A B C D F G Y Z : Obj hM X}
variable {E H : Obj hM X → Obj hM X → Prop}

namespace Grid
open Mirror
variable {w h j : Nat} {i k l : Num M}

noncomputable def pos (w j : Nat) (i : Num M) : Num M :=
  plus (times i (numeral M w)) (numeral M j)

theorem posDef (w j : Nat) (d : NumExpr X f) :
    NumExpr X (fun t => pos w j (f t)) := by
  unfold pos
  code_solve

theorem within {l' : Nat} (c : TrueArithmetic M) (h : j < w) :
    ∀ i k : Num M, below i k → below (pos w j i) (pos w l' k) := by
  apply transfer (p := ∀ i k : Nat, i < k → i * w + j < k * w + l') c
  · unfold pos
    repeat' numeric_rule
  intro i k e
  have r := Nat.mul_le_mul_right w (show i+1 ≤ k from e)
  rw [Nat.succ_mul] at r
  omega

theorem aligned (hM : Theory.Models M Z2) (c : TrueArithmetic M) (h : j < w) :
    ∀ i k : Num M, pos w j i = pos w j k → i = k := by
  have f := within (l' := j) c h
  intro i k e
  by_cases t : below i k
  · exact (below_ne hM (f i k t) e).elim
  rcases below_trichotomy hM i k with l|l|l
  · exact (t l).elim
  · exact l
  exact (below_ne hM (f k i l) e.symm).elim

theorem earlier (hM : Theory.Models M Z2) (c : TrueArithmetic M) (u : j < h) (v : h < w) :
    ∀ i k : Num M, (below i k ∨ i = k) → below (pos w j i) (pos w h k) := by
  intro i k l
  rcases l with d|rfl
  · exact within c (Nat.lt_trans u v) _ _ d
  unfold pos
  apply (DiagramPairing.below_add_left_iff hM _ _ _).mpr
  exact transfer (p := j < h) c ((Twin.lit _).lt (Twin.lit _)) u


end Grid
end Inner
#print axioms Inner.Grid.earlier
#print axioms Inner.Grid.aligned

end IHMS2.Internal.Chart
