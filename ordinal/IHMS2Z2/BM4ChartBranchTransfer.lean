import IHMS2Z2.BM4ChartArithmeticTransfer
import IHMS2Z2.BM4InternalOrder
import IHMS2Z2.BM4ChartNumericOrder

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

open DiagramFormula (numberQuantifiers)
open Z2BM4.CertifiedPresentation
open Item1IntrinsicSevenChallenger (sentence)
namespace Inner
variable {X : Real M} {p : CertifiedPresentation.Binary}

theorem accurate (a : Accurate M) (hM : Theory.Models M Z2) (X : Real M) :
    Accurate (model hM X) := fun φ d => ((Sync.empty hM X).arithmetic φ d.1).mpr (a φ d)

theorem rel_iff (hM : Theory.Models M Z2) (X : Real M) (u : numberQuantifiers p = true)
    (x y : Num M) :
    CertifiedPresentation.Rel (M := model hM X) p x y ↔ CertifiedPresentation.Rel p x y :=
  (((Sync.empty hM X).push (s := N) (x := y) (y := y) rfl).push (s := N)
    (x := x) (y := x) rfl).arithmetic p u

theorem keepBranch (d : numberQuantifiers p = true) (hM : Theory.Models M Z2)
    (H : Real M) (a : Branch p H) :
    ∃ W : Real (model hM H), Branch p W := by
  obtain ⟨U,e⟩ := retained hM H
  have c (i x : Num M) : column (M := model hM H) U i x ↔ column H i x := e (pair i x)
  refine ⟨U,?_,?_⟩
  · intro i
    obtain ⟨x,t,g⟩ := a.1 i
    exact ⟨x,(c i x).mpr t,fun y r => g y ((c i y).mp r)⟩
  · intro i x y b s
    exact (rel_iff hM H d y x).mpr (a.2 _ _ _ ((c i x).mp b) ((c (succ i) y).mp s))

theorem noBranch (tr : WeakOrder (model hM X) p)
    (d : Well (CodeLe (hM := hM) (X := X) (relIn hM X p)) Codes) :
    ∀ U : Real (model hM X), ¬ Branch p U := by
  intro U b
  let R : Obj hM X := U
  have e : ∀ i, ∃ n, R.has (pair i n) ∧ ∀ k, R.has (pair i k) → k = n := b.1
  have s := codeSequence e
  apply d R (fun i => (s i).1)
  exact codeDescent (relInDef hM X p) tr.trans
    (fun i => b.2 i _ _ (s i).2 (s (succ i)).2)

end Inner
end IHMS2.Internal.Chart
