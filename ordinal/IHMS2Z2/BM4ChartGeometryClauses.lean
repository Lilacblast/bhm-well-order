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

/-- Numerical names of the statements retained from the geometry proof. -/
def node (k h : Nat) (p : D) := O.join (O.lit k) (O.join (O.lit h) p)
def source (p : D) := O.node 0 0 p
def beginAt (p : D) := O.node 1 0 p
def geo (h : Nat) (p : D) := O.node 2 h p
def ready (h : Nat) (p : D) := O.node 3 h p
def track (h : Nat) (p q a : D) := O.node 4 h (O.join p (O.join q a))

def fromSource (w h : Nat) (I : D → Prop) : Rule D := fun S z =>
  (∃ p, I p ∧ z = O.source p) ∨
  (∃ p x, S (O.source p) ∧ O.lt x (O.width p) ∧ z = O.source (O.point p x)) ∨
  (∃ p, S (O.source p) ∧ z = O.beginAt p) ∨
  (∃ p, S (O.source p) ∧ 0 < h ∧ h < w ∧ z = O.ready h p)

def fromGeo (h : Nat) : Rule D := fun S z =>
  (∃ p x, S (O.geo h p) ∧ O.active p 1 x ∧ z = O.beginAt (O.point p x)) ∨
  (∃ p, S (O.geo (h+1) p) ∧ 0 < h ∧ (z = O.geo h p ∨ z = O.ready h p)) ∨
  (∃ p q, S (O.geo h p) ∧ O.bare h p q ∧ z = O.geo h q)

def fromReady (h : Nat) : Rule D := fun S z =>
  (∃ p x, S (O.ready h p) ∧ O.active p (h+1) x ∧ z = O.ready h (O.point p x)) ∨
  (∃ p q a, S (O.ready h p) ∧ S (O.geo h q) ∧ S (O.track h p q a) ∧ z = O.ready h q)

def fromLift (h : Nat) : Rule D := fun S z =>
  (∃ p q, S (O.beginAt p) ∧ O.lift 0 p q ∧
    (z = O.geo 1 q ∨ z = O.track 1 p q (O.floor p))) ∨
  (∃ p q, S (O.geo h p) ∧ S (O.ready h p) ∧ O.lift h p q ∧
    (z = O.geo (h+1) q ∨ z = O.track (h+1) p q (O.floor p)))

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

variable {I : Nat → Prop} {Y : Num M → Prop} {w h i : Nat}

theorem Bridge.node (e : Bridge L J) (k h : Nat) (v : Value x a) :
    Value (fun t => L.node k h (x t)) (fun t => J.node k h (a t)) :=
  e.join.app (e.lit _) (e.join.app (e.lit _) v)

theorem Bridge.point (e : Bridge L J) (v : Value x a) (u : Value y b) :
    Value (fun t => L.point (x t) (y t)) (fun t => J.point (a t) (b t)) :=
  e.join.app (e.one.app v) u

macro "proof_rule " e:ident ppSpace r:ident : tactic =>
  `(tactic| first
    | assumption
    | with_reducible apply Law.ex
    | with_reducible apply Law.or
    | with_reducible apply Law.and
    | with_reducible apply Value.eq
    | with_reducible apply premise $r
    | with_reducible apply Bridge.node $e
    | with_reducible apply Bridge.point $e
    | with_reducible apply Rel2.app (Bridge.lift $e _)
    | with_reducible apply Rel2.app (Bridge.bare $e _)
    | with_reducible apply Rel2.app (Bridge.active $e _)
    | apply sameTruth
    | site_rule $e)

theorem Bridge.fromSource (e : Bridge L J) (d : Rel1 I Y) (w h) :
    Uniform (L.fromSource w h I) (J.fromSource w h Y) := by
  intro P Q r B i' j k l m n u v t
  unfold Ops.fromSource source beginAt ready width layout
  repeat' first | apply Rel1.app d | proof_rule e r

theorem Bridge.fromGeo (e : Bridge L J) (h) :
    Uniform (L.fromGeo h) (J.fromGeo h) := by
  intro P Q r B i' j k l m n u v t
  unfold Ops.fromGeo geo beginAt ready
  repeat' proof_rule e r

theorem Bridge.fromReady (e : Bridge L J) (h) :
    Uniform (L.fromReady h) (J.fromReady h) := by
  intro P Q r B i' j k l m n u v t
  unfold Ops.fromReady geo ready track
  repeat' proof_rule e r

theorem Bridge.fromLift (e : Bridge L J) (h) :
    Uniform (L.fromLift h) (J.fromLift h) := by
  intro P Q r B i' j k l m n u v t
  unfold Ops.fromLift geo ready track beginAt floor
  repeat' proof_rule e r

end Arithmetic
#print axioms Arithmetic.Bridge.fromGeo
#print axioms Arithmetic.Bridge.fromLift

end IHMS2.Internal.Chart
