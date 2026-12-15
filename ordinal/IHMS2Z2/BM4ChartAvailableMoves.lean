import IHMS2Z2.BM4ChartProjectComposition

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


variable {K : Tables} {w : Nat}

namespace Board
variable (b : Board M K w)
variable {x y z p q i j k l : Num M}

theorem eraseExists (h : Nat) : ∀ p, ∃ q, b.ops.bare h p q := by
  refine transfer b.trueNat ?_ (K.bareExists h)
  exact Law.all (Law.ex (b.link.bare h Twin.top.up Twin.top))

theorem raiseOn (h : Nat) : ∀ p, b.ops.active p (h+1) (b.ops.root p) →
    ∃ q, b.ops.lift h p q := by
  have u : ∀ p, K.ops.active p (h+1) (K.ops.root p) → ∃ q, K.ops.lift h p q :=
    fun p r => K.liftExists p h (r.1 0 (Nat.zero_lt_succ h)) (r.1 h (Nat.lt_succ_self _))
  refine transfer b.trueNat ?_ u
  apply Law.all
  apply Law.imp
  · exact (b.link.active (h+1)).app Value.top (b.link.two.app Value.top)
  exact Law.ex (b.link.lift h Twin.top.up Twin.top)

theorem beginActive :
    ∀ p, b.ok (b.ops.beginAt p) → b.ops.active p 1 (b.ops.root p) := by
  have u : ∀ p, b.code (K.ops.beginAt p) → K.ops.active p 1 (K.ops.root p) :=
    fun p a => (K.supportIff w ..).mpr (b.start p a).2.2.2.1
  refine transfer b.trueNat ?_ u
  apply Law.all
  exact (b.proof.app (b.link.node 1 0 Value.top)).imp
    ((b.link.active 1).app Value.top (b.link.two.app Value.top))

theorem readyActive (h) :
    ∀ p, b.ok (b.ops.ready h p) → b.ops.active p (h+1) (b.ops.root p) := by
  have u : ∀ p, b.code (K.ops.ready h p) → K.ops.active p (h+1) (K.ops.root p) :=
    fun p a => (K.supportIff w ..).mpr (b.enabled h p a).active
  refine transfer b.trueNat ?_ u
  apply Law.all
  exact (b.proof.app (b.link.node 3 h Value.top)).imp
    ((b.link.active (h+1)).app Value.top (b.link.two.app Value.top))

theorem geoActive (h) :
    ∀ p, b.ok (b.ops.geo h p) → b.ops.active p h (b.ops.root p) := by
  have u : ∀ p, b.code (K.ops.geo h p) → K.ops.active p h (K.ops.root p) :=
    fun p a => (K.supportIff w ..).mpr (b.geom h p a).1.active
  refine transfer b.trueNat ?_ u
  apply Law.all
  exact (b.proof.app (b.link.node 2 h Value.top)).imp
    ((b.link.active h).app Value.top (b.link.two.app Value.top))

end Board

end Arithmetic
#print axioms Arithmetic.Board.eraseExists
#print axioms Arithmetic.Board.raiseOn
#print axioms Arithmetic.Board.geoActive

end IHMS2.Internal.Chart
