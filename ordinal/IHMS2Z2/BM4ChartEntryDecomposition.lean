import IHMS2Z2.BM4ChartPathTransport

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


open IHMS2.Copies IHMS2.Marked IHMS2.Spine IHMS2.Link

theorem Tables.entryOn (K : Tables) (p h y) (v : K.ops.revisit h p y) :
    ∃ x, K.ops.firstReturn h p x ∧ (y = x ∨ K.ops.earlierAt h p y x) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases e : ∃ z, K.ops.earlierAt h p y z
    · obtain ⟨z,l⟩ := e
      obtain ⟨x,s,rfl|t⟩ := ih z l.2.1 l.1
      · exact ⟨_,s,.inr l⟩
      exact ⟨x,s,.inr ⟨s.1,Nat.lt_trans t.2.1 l.2.1,(K.pathIff ..).mpr
        (transit ((K.pathIff ..).mp t.2.2) ((K.pathIff ..).mp l.2.2))⟩⟩
    exact ⟨y,⟨v,fun z m => e ⟨z,m⟩⟩,.inl rfl⟩

namespace Board
variable {K : Tables} {w : Nat} (b : Board M K w)


theorem hasEntry (h) : ∀ p y, b.ops.revisit h p y →
      ∃ x, b.ops.firstReturn h p x ∧ (y = x ∨ b.ops.earlierAt h p y x) := by
  have t : ∀ p y, K.ops.revisit h p y →
      ∃ x, K.ops.firstReturn h p x ∧ (y = x ∨ K.ops.earlierAt h p y x) :=
    fun _ _ v => K.entryOn _ _ _ v
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.imp ((e.revisit h).app Value.top.up Value.top)
  apply Law.ex
  apply Law.and ((e.firstReturn h).app Value.top.up.up Value.top)
  exact (Twin.top.up.eq Twin.top).or
    (readPair (e.earlierAt h) Value.top.up.up Value.top.up Twin.top)

end Board

end Arithmetic
#print axioms Arithmetic.Tables.entryOn
#print axioms Arithmetic.Board.hasEntry

end IHMS2.Internal.Chart
