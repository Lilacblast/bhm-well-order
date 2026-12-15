import IHMS2Z2.BM4ChartCertifiedProjections
import IHMS2Z2.BM4ChartMatrixSeeds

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

/-- Geometry has a standard interpretation and a uniform arithmetic presentation.
    The model only needs to be closed under the displayed generation rules. -/
structure Board (M : Structure.{0,0,0,0} sig) (K : Tables) (w : Nat) where
  trueNat : TrueArithmetic M
  j : Num M → Num M → Num M
  l : Num M → Num M
  r : Num M → Num M
  k : Num M → Num M → Num M
  link : Bridge K.ops (Arith M j l r k)
  initial : Nat → Nat → Prop
  input : Num M → Num M → Prop
  mirror : Rel2 initial input
  code : Nat → Prop
  ok : Num M → Prop
  proof : Rel1 code ok
  closed : respects ((Arith M j l r k).rules w (fun p => ∃ i, input i p)) ok
  orig : ∀ p, code (K.ops.source p) → K.Original w p
  start : ∀ p, code (K.ops.beginAt p) → K.Start w p
  geom : ∀ h p, code (K.ops.geo h p) → K.Geo w h p
  enabled : ∀ h p, code (K.ops.ready h p) → K.Ready w h p
  marked : ∀ h p q a, code (K.ops.track h p q a) → K.Track w h p q a

namespace Board
variable {K : Tables} {w : Nat}
noncomputable abbrev ops (b : Board M K w) := Arith M b.j b.l b.r b.k

theorem existsFor (t : TrueArithmetic M)
    {j : Num M → Num M → Num M} {l r : Num M → Num M} {k : Num M → Num M → Num M}
    {s : Nat → Nat} {f : Num M → Num M} {u : Nat → Nat → Nat} {g : Num M → Num M → Num M}
    (e : Bridge K.ops (Arith M j l r k)) (c : Codes K.ops.bit)
    (d : ∀ p, K.ops.seeds s u p → K.Original w p) (a : Unary s f) (v : BinaryFn u g) :
    ∃ b : Board M K w, b.initial = K.ops.startSheet s u := by
  obtain ⟨P,Q,d₁,d₂,d₃,d₄,d₅,d₆,d₇⟩ := K.certify t e rfl c d (e.seeds a v)
  exact ⟨⟨t,j,l,r,k,e,_,_,e.startSheet a v,P,Q,d₁,d₂,d₃,d₄,d₅,d₆,d₇⟩,rfl⟩
end Board

end Arithmetic
#print axioms Arithmetic.Board.existsFor

end IHMS2.Internal.Chart
