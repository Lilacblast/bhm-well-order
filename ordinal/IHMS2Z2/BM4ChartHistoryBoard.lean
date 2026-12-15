import IHMS2Z2.BM4ChartHistorySeeds
import IHMS2Z2.BM4ChartBoard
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

namespace Input
variable {w : Nat}

theorem install (t : TrueArithmetic M) (l : 0 < w) :
    ∃ b : Board M nativeTables w,
      b.initial = nativeTables.ops.startSheet (width w) (field w) := by
  obtain ⟨j,u,r,k,e⟩ := getOps t
  obtain ⟨f,a⟩ := unary t (widthPR w)
  obtain ⟨g,d⟩ := binary t (fieldPR w)
  exact Board.existsFor t e tableCodes (valid l) a d

end Input

end Arithmetic
#print axioms Arithmetic.Input.install

end IHMS2.Internal.Chart
