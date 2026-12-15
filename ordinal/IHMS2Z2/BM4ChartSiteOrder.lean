import IHMS2Z2.BM4ChartStrand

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

def agrees (f : D → D → D) (p q k : D) :=
  ∀ j, O.lt j k → f p j = f q j

def strict (w : Nat) (f : D → D → D) (p q : D) :=
  (O.lt (O.length w p) (O.length w q) ∧ O.agrees f p q (O.length w p)) ∨
  ∃ k, O.lt k (O.length w p) ∧ O.lt k (O.length w q) ∧ O.agrees f p q k ∧
    O.prior (f p k) (f q k)

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

variable {f : Nat → Nat → Nat} {g : Num M → Num M → Num M}

theorem Bridge.agrees (e : Bridge L J) (r : BinaryFn f g)
    (i : Value x a) (j : Value y b) (k : Value z c) :
    Law (fun v => L.agrees f (x v) (y v) (z v)) (fun v => J.agrees g (a v) (b v) (c v)) := by
  unfold Ops.agrees
  apply Law.all
  exact (e.lt.app Value.top k.up).imp
    ((r.app i.up Value.top).eq (r.app j.up Value.top))

theorem Bridge.strict (e : Bridge L J) (w : Nat) (r : BinaryFn f g) :
    Rel2 (L.strict w f) (J.strict w g) := by
  intro B x y a b u v
  unfold Ops.strict
  repeat' first | with_reducible apply e.agrees r | with_reducible apply Rel2.app e.prior | with_reducible apply e.length | with_reducible apply BinaryFn.app r | site_rule e

namespace Tables
open IHMS2.Marked IHMS2.Field
variable (K : Tables)

theorem agreesIff (w h p q k) :
    K.ops.agrees (K.stream w h) p q k ↔
      Marked.Prefix (K.letters w h p) (K.letters w h q) 0 k := by
  unfold Ops.agrees stream Marked.Prefix
  simp only [K.symbolEq,Nat.zero_le,true_implies]
  rfl

noncomputable def text (w h p : Nat) :=
  ribbon (code (K.T p) h (K.ops.root p)) w (K.ops.mass p)

theorem strictIff (w h p q) :
    K.ops.strict w (K.stream w h) p q ↔ Lex (K.text w h p) (K.text w h q) := by
  unfold Ops.strict text ribbon
  rw [lexRun]
  simp only [K.agreesIff,Nat.zero_add,Nat.zero_le,true_and]
  unfold stream
  simp only [K.symbolLt]
  rfl
end Tables

end Arithmetic
#print axioms Arithmetic.Tables.strictIff
#print axioms Arithmetic.Bridge.strict

end IHMS2.Internal.Chart
