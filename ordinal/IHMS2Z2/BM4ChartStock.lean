import IHMS2Z2.BM4ChartLocalSign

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

namespace Ops
variable (O : Ops D)

def stock (p : D) := ∀ j i r, O.flag p j i = O.next r → O.lt r (O.floor p)
def admits (tagsOnly : Prop) (k a : D) :=
  (∃ i n, O.lt i k ∧ a = O.sym 0 i n) ∨
  (∃ n, a = O.sym 2 (O.lit 0) n) ∨
  (¬ tagsOnly ∧ ∃ n, a = O.sym 1 (O.lit 0) n)

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem Bridge.stock (e : Bridge L J) : Rel1 L.stock J.stock := by
  intro B x a u
  unfold Ops.stock flag floor
  repeat' site_rule e

theorem Bridge.admits (e : Bridge L J) (p : Prop)
    (u : Value x a) (v : Value y b) :
    Law (fun i => L.admits p (x i) (y i)) (fun i => J.admits p (a i) (b i)) := by
  have t := u.up.up
  have g := v.up.up
  have r := v.up
  unfold Ops.admits sym
  repeat' first | assumption | with_reducible apply sameTruth | site_rule e

theorem Bridge.stockRead {K : Tables} (e : Bridge K.ops J) (t : TrueArithmetic M)
    {w h : Nat} {f : Num M → Num M → Num M}
    (a : BinaryFn (K.stream w h) f)
    (c : ∀ p, K.ops.stock p → ∀ i, K.ops.admits (h = 0) (K.ops.floor p) (K.stream w h p i)) :
    ∀ p, J.stock p → ∀ i, J.admits (h = 0) (J.floor p) (f p i) := by
  refine transfer t ?_ c
  apply Law.all
  apply Law.imp (e.stock Twin.top)
  apply Law.all
  exact e.admits _ (e.one.app (e.two.app (e.one.app Value.top.up))) (a.app Value.top.up Value.top)

end Arithmetic
#print axioms Arithmetic.Bridge.stockRead

end IHMS2.Internal.Chart
