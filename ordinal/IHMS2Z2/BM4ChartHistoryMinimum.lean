import IHMS2Z2.BM4ChartBranchTransfer
import IHMS2Z2.BM4ChartLeadBoard
import IHMS2Z2.BM4ChartAllLevels

/-! All columns of a nonempty numbered BHM term belong to its first tree.
    Thus the leading relation here already compares complete terms. -/
namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramColumns (Num Real)
open Item1IntrinsicSevenChallenger (sentence)
open Columns Copies

namespace Inner
variable {p : CertifiedPresentation.Binary} {m : Nat}

theorem leadOrder (a : History.Presents p (History.Lead m)) : WeakOrder fullModel p := by
  constructor
  · exact fun i j k l h => (a.2 i k).mpr (matTrans ((a.2 _ _).mp l) ((a.2 _ _).mp h))
  intro i j k l
  rcases matTri (History.matrix m i) (History.matrix m k)
    with e|e|e
  · exact .inl ((a.2 _ _).mpr e)
  · have t : History.Lead m i j := (a.2 i j).mp l
    unfold History.Lead at t
    rw [e] at t
    exact .inr ((a.2 _ _).mpr t)
  exact .inr ((a.2 _ _).mpr (matTrans e ((a.2 _ _).mp l)))

theorem historyMinimum (d : 0 < m) (a : History.Presents p (History.Lead m))
    (M : Structure.{0,0,0,0} sig) (hM : Theory.Models M Z2) (c : Accurate M) :
    (sentence p).TrueIn M := by
  apply (minimum_iff hM _).mpr
  intro H e
  obtain ⟨U,b⟩ := keepBranch a.1 hM H e
  have k := accurate c hM H
  obtain ⟨s,t⟩ := Arithmetic.Input.assemble (M := model hM H) k d a
  obtain ⟨v⟩ := s.leadingObserved d (L := relIn hM H p) t (s.allLevels d)
  exact noBranch ((leadOrder a).transfer a.1 k) v.good U b

theorem historyDerivation (m : Nat) (d : 0 < m) :
    ∃ p : CertifiedPresentation.Binary, History.Presents p (History.Lead m) ∧
      Nonempty (HilbertDerivation Z2 [] (sentence p)) := by
  have pr : Primrec₂ (History.test m) :=
    History.testPR.comp ((Primrec.const m).pair Primrec.id)
  obtain ⟨p,num,eq⟩ := History.presentsBool pr
  have a : History.Presents p (History.Lead m) :=
    ⟨num,fun i j => (eq i j).trans (History.testIff m i j)⟩
  obtain ⟨t,ht,der⟩ := guardedMinimum (p := p) (historyMinimum d a)
  refine ⟨guard t p,⟨numeric_guard ht num,fun i j => ?_⟩,⟨NativeCompleteness.derive der⟩⟩
  exact (read_guard t p _ _).trans ((and_iff_right ht.2).trans (a.2 i j))

#print axioms historyDerivation
end Inner
end IHMS2.Internal.Chart
