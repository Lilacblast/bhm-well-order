import IHMS2Z2.BM4ChartGridCells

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
theorem nextLT : ∀ x y : Num M, below (succ x) (succ y) ↔ below x y := by
  apply transfer (p := ∀ x y : Nat, x.succ < y.succ ↔ x < y) b.ambientArithmetic
  · repeat' numeric_rule
  exact fun _ _ => Nat.succ_lt_succ_iff

theorem keyRise (p h x y) :
    b.O.rises p h x y ↔ below (b.gridHeight p h x) (b.gridHeight p h y) := by
  change (b.O.plain p (b.O.lit h) y ∧
    (¬b.O.plain p (b.O.lit h) x ∨ below (b.O.load p (b.O.lit h) x) (b.O.load p (b.O.lit h) y))) ↔ _
  unfold gridHeight
  by_cases t : b.O.plain p (b.O.lit h) y
  · rw [if_pos t]
    by_cases e : b.O.plain p (b.O.lit h) x
    · rw [if_pos e,b.nextLT]
      simp [t,e]
    rw [if_neg e]
    have pos (i : Num M) : below (zero M) (succ i) := ⟨i,b.zeroPlus _⟩
    simp [t,e,pos]
  rw [if_neg t]
  exact iff_of_false (fun u => t u.1) (DiagramColumns.below_zero hM _)

theorem heightRise (d : 0 < w) (u : h < w) (p x y) :
    below (Grid.height w (b.line d 0 p) h x) (Grid.height w (b.line d 0 p) h y) ↔
      b.O.rises p h (plus (b.O.root p) x) (plus (b.O.root p) y) := by
  rw [b.gridValue d u,b.gridValue d u,b.keyRise]

theorem shiftRight (hM : Theory.Models M Z2) (b₀ x y : Num M) (u : below (plus b₀ x) y) :
    ∃ j, y = plus b₀ j ∧ below x j := by
  obtain ⟨k,z⟩ := u
  refine ⟨plus x (succ k),?_,k,rfl⟩
  exact z.symm.trans (DiagramPairing.add_assoc hM _ _ _)

theorem gridOn (d : 0 < w) (u : h ≤ w) (p x y) :
    Grid.On w (b.line d 0 p) h x y ↔
      b.O.On p h (plus (b.O.root p) x) (plus (b.O.root p) y) := by
  induction h generalizing x with
  | zero =>
    rw [Grid.On,Ops.On]
    exact or_congr (DiagramPairing.below_add_left_iff hM _ _ _).symm
      ⟨congrArg (plus (b.O.root p)),DiagramPairing.add_left_injective hM⟩
  | succ h ih =>
    have s := ih (Nat.le_of_succ_le u)
    rw [Grid.On,Ops.On,s x]
    apply and_congr_right
    intro _
    constructor
    · intro r z v l
      obtain ⟨j,rfl,g⟩ := shiftRight hM _ _ _ l
      exact (b.heightRise d u _ _ _).mp (r _ ((s j).mpr v) g)
    intro r z v l
    exact (b.heightRise d u _ _ _).mpr
      (r _ ((s z).mp v) ((DiagramPairing.below_add_left_iff hM _ _ _).mpr l))

theorem gridGate (d : 0 < w) (u : h < w) (p x y) :
    Grid.Gate w (b.line d 0 p) h x y ↔
      b.O.gate p h (plus (b.O.root p) x) (plus (b.O.root p) y) := by
  have s := fun x => b.gridOn d (Nat.le_of_lt u) p x y
  rw [Grid.Gate,Ops.gate,s x]
  apply and_congr_right
  intro _
  constructor
  · intro r z v l k
    obtain ⟨j,rfl,g⟩ := shiftRight hM _ _ _ l
    exact (b.heightRise d u _ _ _).mp
      (r _ ((s j).mpr v) g ((DiagramPairing.below_add_left_iff hM _ _ _).mp k))
  intro r z v l k
  exact (b.heightRise d u _ _ _).mpr (r _ ((s z).mp v)
    ((DiagramPairing.below_add_left_iff hM _ _ _).mpr l)
    ((DiagramPairing.below_add_left_iff hM _ _ _).mpr k))

end Arithmetic.Board
#print axioms Arithmetic.Board.keyRise
#print axioms Arithmetic.Board.gridOn
#print axioms Arithmetic.Board.gridGate

end IHMS2.Internal.Chart
