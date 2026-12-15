import IHMS2Z2.BM4ChartInitialOrder
import IHMS2Z2.BM4ChartRootTransfer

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


open BHM.Engine IHMS2.Columns IHMS2.History
open IHMS2.Copies IHMS2.Marked IHMS2.Field IHMS2.Field.Letter
namespace Input
variable {w i k j x p q : Nat}

theorem meets (d : 0 < w) :
    Meets nativeTables.ops (nativeTables.ops.startSheet (width w) (field w))
      (Lead w) (fun p q => Lex (nativeTables.text w 0 p) (nativeTables.text w 0 q)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j a
    obtain ⟨p,t⟩ := existsAt a
    have l : nativeTables.ops.plain p 0 (nativeTables.ops.root p) := by
      unfold Ops.plain Ops.flag
      rw [t.2.2.2.2.2]
      exact nativeTables.first ..
    obtain ⟨q,u⟩ := nativeTables.liftExists p 0 l l
    exact ⟨q,p,t,u⟩
  · rintro i j q r ⟨p,t,l⟩ ⟨s,u,v⟩
    exact compareRoot d t l u v
  rintro i q ⟨p,t,l⟩
  rw [l.2.1,t.2.2.1]
  rfl

theorem assemble (t : TrueArithmetic M) (d : 0 < w)
    {φ : CertifiedPresentation.Binary} (f : History.Presents φ (Lead w)) :
    ∃ b : Board M nativeTables w, Meets b.ops b.input
      (CertifiedPresentation.Rel (M := M) φ) (b.strict d 0) := by
  obtain ⟨b,a⟩ := install t d
  refine ⟨b,b.matchFirst d (presentation f) ?_⟩
  rw [a]
  exact meets d
end Input

end Arithmetic
#print axioms Arithmetic.Input.meets
#print axioms Arithmetic.Input.assemble

end IHMS2.Internal.Chart
