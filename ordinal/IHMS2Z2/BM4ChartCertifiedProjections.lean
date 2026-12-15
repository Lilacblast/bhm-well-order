import IHMS2Z2.BM4ChartExitSoundness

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

namespace Tables
variable (K : Tables)
variable {p q i j k h l w x y z n r : Nat}

variable {u v a b : Nat} {I : Nat → Prop}

theorem preserves (d : ∀ p, I p → K.Original w p) :
    respects (K.ops.rules w I) (K.holds w) := by
  rintro z ⟨h,_,e⟩
  rcases e with s|g|r|l|a|u|b|t|⟨i,_,v|v⟩
  · exact K.validSource d h z s
  · exact K.validGeo w h z g
  · exact K.validReady w h z r
  · exact K.validLift w h z l
  · exact K.validAcross w h z a
  · exact K.validUp w h z u
  · exact K.validBoth w h z b
  · exact K.validThrough w h z t
  · exact K.validUndoBare w h i z v
  exact K.validUndoLift w h i z v

/-- An arithmetic family of witnesses with every geometric rule, including both
    directions of transport through an exit. Soundness refers to the original,
    unrestricted interpretation in the standard model only. -/
theorem certify {J : Ops (Num M)} {Y : Num M → Prop}
    (t : TrueArithmetic M) (e : Bridge K.ops J) (b : J.lt = below)
    (c : Codes K.ops.bit) (d : ∀ p, I p → K.Original w p) (f : Rel1 I Y) :
    ∃ P Q, Rel1 P Q ∧ respects (J.rules w Y) Q ∧
      (∀ p, P (K.ops.source p) → K.Original w p) ∧
      (∀ p, P (K.ops.beginAt p) → K.Start w p) ∧
      (∀ h p, P (K.ops.geo h p) → K.Geo w h p) ∧
      (∀ h p, P (K.ops.ready h p) → K.Ready w h p) ∧
      ∀ h p q a, P (K.ops.track h p q a) → K.Track w h p q a := by
  obtain ⟨law,closed,g⟩ := Uniform.transport (e.program f w) t e K.ordinary b c
    (finiteRules K.ops w I) _ (K.preserves d)
  exact ⟨_,_,law,closed,fun _ l => (K.hs ..).mp (g _ l),fun _ l => (K.hb ..).mp (g _ l),
    fun _ _ l => (K.hg ..).mp (g _ l),fun _ _ l => (K.hr ..).mp (g _ l),
    fun _ _ _ _ l => (K.ht ..).mp (g _ l)⟩

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.preserves
#print axioms Arithmetic.Tables.certify

end IHMS2.Internal.Chart
