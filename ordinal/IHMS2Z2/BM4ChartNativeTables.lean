import IHMS2Z2.BM4ChartFiniteMoves
import IHMS2Z2.BM4ChartTableLanguage

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

namespace Arithmetic
open Mirror FiniteRules
variable {D : Type}

open IHMS2.Copies IHMS2.Marked IHMS2.Field IHMS2.Field.Letter
open IHMS2.Spine IHMS2.Link

theorem readListZero (c : Nat) :
    ∃ n, ∀ i, n ≤ i → readList c i = 0 := by
  let a := (Encodable.decode (α := List Nat) c).getD []
  refine ⟨a.length,fun i l => ?_⟩
  simp only [readList,History.lookup,Nat.unpair_pair]
  rw [List.getElem?_eq_none l]
  rfl

theorem finiteStore (f : Nat → Nat) (n : Nat) (t : ∀ i, n ≤ i → f i = 0) :
    ∃ c : Nat, ∀ i, readList c i = f i := by
  refine ⟨Encodable.encode ((List.range n).map f),fun i => ?_⟩
  by_cases h : i < n
  · simp [readList,History.lookup,List.getElem?_range h]
  rw [t _ (Nat.le_of_not_lt h)]
  simp [readList,History.lookup,List.getElem?_eq_none (show (List.range n).length ≤ i by simp;omega)]

def nativeTables : Tables where
  join := Nat.pair
  one i := i.unpair.1
  two i := i.unpair.2
  nth := readList
  first i j := by simp
  second i j := by simp
  split := Nat.pair_unpair
  blank := by decide
  ends t := by
    obtain ⟨n,d⟩ := readListZero t
    exact ⟨n,fun i j h => d _ (h.elim (fun v => Nat.le_trans v (Nat.left_le_pair i j))
      (fun v => Nat.le_trans v (Nat.right_le_pair i j)))⟩
  write f n h := by
    obtain ⟨c,d⟩ := finiteStore (fun i => f i.unpair.1 i.unpair.2) (Nat.pair n n) (by
      intro i a
      apply h
      apply Classical.byContradiction
      intro e
      have l := Nat.pair_lt_pair_left i.unpair.2 (show i.unpair.1 < n by omega)
      have u := Nat.pair_lt_pair_right n (show i.unpair.2 < n by omega)
      rw [Nat.pair_unpair] at l
      omega)
    exact ⟨c,fun i j => by rw [d];simp⟩

theorem nativeOps : nativeTables.ops = natOps := rfl

end Arithmetic
#print axioms Arithmetic.nativeTables

end IHMS2.Internal.Chart
