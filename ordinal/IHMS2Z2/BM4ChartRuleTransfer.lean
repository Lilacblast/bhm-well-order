import IHMS2Z2.BM4ChartFiniteRules

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

open DiagramFormula (numberQuantifiers)
namespace Mirror
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}
variable {p q : Val fullModel B → Prop} {u w : Val M B → Prop}

open FiniteRules

def Rel1 (p : Nat → Prop) (q : Num M → Prop) :=
  ∀ ⦃B : SortContext sig⦄ ⦃x : Val fullModel B → Nat⦄ ⦃a : Val M B → Num M⦄,
    Twin x a → Law (fun v => p (x v)) (fun v => q (a v))

theorem Rel1.app {p : Nat → Prop} {q : Num M → Prop}
    (d : Rel1 p q) (h : Value x a) : Law (fun v => p (x v)) (fun v => q (a v)) :=
  h.bind (r := fun _ => p) (s := fun _ => q) (d Twin.top)

variable {r : Rule Nat} {s : Rule (Num M)} {bit : Nat → Nat → Prop}
variable {readBit : Num M → Num M → Prop}

/-- It suffices to translate the clauses evaluated at a bounded set
    of numerical facts. Their meaning in the original proof is unrestricted. -/
def FiniteLaw (bit : Nat → Nat → Prop) (readBit : Num M → Num M → Prop)
    (r : Rule Nat) (s : Rule (Num M)) :=
  ∀ ⦃B : SortContext sig⦄ ⦃b c x : Val fullModel B → Nat⦄ ⦃l k a : Val M B → Num M⦄,
    Twin b l → Twin c k → Twin x a →
    Law (fun v => r (mask (· < ·) bit (b v) (c v)) (x v))
      (fun v => s (mask below readBit (l v) (k v)) (a v))

theorem forcedLaw (e : Rel2 bit readBit) (p : FiniteLaw bit readBit r s) :
    Rel1 (derived bit r) (forced below readBit s) := by
  intro B x a t
  unfold derived forced accepts
  apply Law.ex
  apply Law.all
  apply Law.imp
  · apply Law.all
    apply Law.imp (Twin.top.lt Twin.top.up.up)
    apply Law.imp (p Twin.top.up.up Twin.top.up Twin.top)
    exact Law.and (Twin.top.lt Twin.top.up.up) (e Twin.top.up Twin.top)
  exact Law.and (t.up.up.lt Twin.top.up) (e Twin.top t.up.up)

theorem derivedTransfer (h : TrueArithmetic M) (e : Rel2 bit readBit)
    (p : FiniteLaw bit readBit r s) (v : Codes bit) (u : positive r)
    {P : Nat → Prop} {q : Num M → Prop} (d : Rel1 P q) {T : Nat → Prop}
    (f : respects r T) (g : ∀ i, T i → P i) :
    ∀ i, forced below readBit s i → q i :=
  transfer (p := ∀ i, derived bit r i → P i) h
    (Law.all (Law.imp (forcedLaw e p Twin.top) (d Twin.top)))
    (fun _ a => g _ (sound v u f a))

end Mirror


open OrdinalChart (Code IsWellOrder InitialIso Below)
open OrdinalTypes (Label OrdType typeOf)
variable {hM : Theory.Models M Z2}

open Inner OP Machine
open Mirror
theorem Mirror.Rel1.form {X : Real M} {u : OrdType hM → Num M} {p : Nat → Prop}
    {q : Num M → Prop} (d : Rel1 (M := model hM X) p q) (e : NumExpr X u) :
    Form X (fun t => q (u t)) := by
  obtain ⟨φ,_,_,a⟩ := d (B := [N]) Twin.top
  have k := pushNum (AssignmentExpr.const Env.empty) e
  exact (k.formula φ).congr (fun t => a _)

#print axioms Mirror.forcedLaw
#print axioms Mirror.derivedTransfer
#print axioms Mirror.Rel1.form

end IHMS2.Internal.Chart
