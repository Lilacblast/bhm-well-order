import IHMS2Z2.BM4ChartHistoryMinimum
import Z2BM4.Equality

/-! The minimum theorem is proved uniformly in the row bound. Its
    derivation yields a ranking strictly below a single BM4 seed. -/
namespace IHMS2.History

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT numberQuantifiers)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open YesMetaZFC.BMS StabilityFrame
open Item1IntrinsicSevenChallenger (sentence externalP)
open Item1IntrinsicZ2Ranking (proofCap closedCommand)
open Item1Reduction.Oracle (seedMatrix)
open DiagramColumns (Num Real member)
open Columns Copies

private theorem onlyNums {C : SortContext sig} (good : S ∉ C) (v : Variable C S) : False := by
  induction C with
  | nil => cases v
  | cons t C ih =>
    cases v with
    | here => exact good List.mem_cons_self
    | there v => exact ih (fun h => good (List.mem_cons_of_mem _ h)) v

private theorem noSet {B F : SortContext sig} (hb : S ∉ B) (hf : S ∉ F)
    (t : Term sig B F S) : False := by
  match t with
  | .bvar v => exact onlyNums hb v
  | .fvar v => exact onlyNums hf v

private theorem numerical {B F : SortContext sig} (φ : Formula sig B F)
    (hb : S ∉ B) (hf : S ∉ F) (ok : numberQuantifiers φ = true) : Arithmetic φ := by
  induction φ with
  | truth | falsum => trivial
  | rel r ts => match ts with | .cons _ (.cons X .nil) => exact (noSet hb hf X).elim
  | @equal _ _ s x y => cases s with | num => rfl | set => exact (noSet hb hf x).elim
  | neg _ ih => exact ih hb hf ok
  | imp _ _ il ir | conj _ _ il ir | disj _ _ il ir | iff _ _ il ir =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨il hb hf l, ir hb hf r⟩
  | forallE s _ ih | existsE s _ ih =>
    cases s with
    | set => cases ok
    | num =>
      refine ⟨rfl,ih ?_ hf ok⟩
      simpa [N,S] using hb

theorem binaryArithmetic {g : Binary} (num : numberQuantifiers g = true) : Arithmetic g :=
  numerical g (by simp) (by simp [S,N]) num

theorem boundedRank (m : Nat) (h : 0 < m) :
    ∃ (top : GeneratedArray) (f : Nat → GeneratedArray),
      (∀ u, GeneratedStrictDescent (f u) top) ∧
      ∀ {u v}, Lead m u v → GeneratedStrictDescent (f u) (f v) := by
  obtain ⟨p,⟨num,e⟩,⟨d⟩⟩ := Internal.Chart.Inner.historyDerivation m h
  have arith := binaryArithmetic num
  let cmd := closedCommand arith d (R := Lead m) (fun u v => (e u v).mpr)
  refine ⟨seedMatrix (proofCap arith d + 3),?_⟩
  obtain ⟨f,t,b⟩ := Item1IntrinsicSourceRanking.rankClosed bm4WellOrdered
    Item1IntrinsicDescriptorHeap.fullSupply externalP (proofCap arith d) _ cmd.1 cmd.2
  exact ⟨f,t,fun {u v} l => b l⟩

#print axioms boundedRank
end IHMS2.History
