import IHMS2Z2.BM4ChartSymbols
import IHMS2Z2.BM4ChartRulePrograms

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

def gateAt (h : Nat) (p j i : D) :=
  anyRow h (fun a => j = O.lit a ∧ O.gate p a (O.root p) (O.add (O.root p) i))

def coneAt (h : Nat) (p j i y : D) :=
  let u := O.cell p j (O.add (O.root p) i)
  (¬ O.lt j (O.lit h) ∧ O.draw u y) ∨
  (O.lt j (O.lit h) ∧
    ((i = O.lit 0 ∧ y = O.sym 2 (O.lit 0) (O.lit 0)) ∨
     (¬ i = O.lit 0 ∧
       ((O.gateAt h p j i ∧ O.rel (O.cell p j (O.root p)) u y) ∨
        (¬ O.gateAt h p j i ∧ O.draw u y)))))

def addr (w : Nat) (j i : D) := O.add j (O.mul i (O.lit w))
def readAt (w h : Nat) (p k y : D) :=
  ∃ j i, O.lt j (O.lit w) ∧ k = O.addr w j i ∧ O.coneAt h p j i y

def mass (p : D) := O.span p (O.root p)
def length (w : Nat) (p : D) := O.mul (O.mass p) (O.lit w)

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem Bridge.gateAt (e : Bridge L J) (h : Nat)
    (u : Value x a) (v : Value y b) (w : Value z c) :
    Law (fun i => L.gateAt h (x i) (y i) (z i)) (fun i => J.gateAt h (a i) (b i) (c i)) := by
  unfold Ops.gateAt root
  apply rowsLaw
  intro n
  repeat' site_rule e

theorem Bridge.coneAt (e : Bridge L J) (h : Nat)
    (u : Value x a) (v : Value y b) (w : Value z c) (s : Value t d) :
    Law (fun i => L.coneAt h (x i) (y i) (z i) (t i))
      (fun i => J.coneAt h (a i) (b i) (c i) (d i)) := by
  unfold Ops.coneAt root sym
  dsimp only
  repeat' first | with_reducible apply e.rel | with_reducible apply Rel2.app e.draw | with_reducible apply e.gateAt | site_rule e

theorem Bridge.readAt (e : Bridge L J) (w h : Nat) : Rel3 (L.readAt w h) (J.readAt w h) := by
  intro B x y z a b c u v s
  unfold Ops.readAt addr
  repeat' first | with_reducible apply e.coneAt | site_rule e

theorem Bridge.mass (e : Bridge L J) (u : Value x a) :
    Value (fun i => L.mass (x i)) (fun i => J.mass (a i)) := by
  unfold Ops.mass root span layout
  repeat' site_rule e

theorem Bridge.length (e : Bridge L J) (w : Nat) (u : Value x a) :
    Value (fun i => L.length w (x i)) (fun i => J.length w (a i)) :=
  e.mul.app (e.mass u) (e.lit w)

end Arithmetic
#print axioms Arithmetic.Bridge.readAt
#print axioms Arithmetic.Bridge.length

end IHMS2.Internal.Chart
