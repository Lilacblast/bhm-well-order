import IHMS2Z2.BM4ChartSites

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

def shift (s b u v : D) :=
  (¬O.one u = O.lit 0 ∧ v = u) ∨ (O.one u = O.lit 0 ∧
    ((¬O.lt b (O.two u) ∧ v = O.join (O.next s) (O.two u)) ∨
      (O.lt b (O.two u) ∧ O.one v = O.lit 0 ∧ O.add b (O.two v) = O.two u)))

def sameOff (h : Nat) (p q : D) :=
  O.layout p = O.layout q ∧ O.root p = O.root q ∧
  ∀ i x, ¬i = O.lit h → O.cell p i x = O.cell q i x

def bare (h : Nat) (p q : D) :=
  O.sameOff h p q ∧ O.floor q = O.floor p ∧
  O.cell q (O.lit h) (O.root p) = O.join (O.lit 0) (O.load p (O.lit h) (O.root p)) ∧
  ∀ x, ¬x = O.root p → O.cell q (O.lit h) x = O.cell p (O.lit h) x

def lift (h : Nat) (p q : D) :=
  O.sameOff h p q ∧ O.floor q = O.next (O.floor p) ∧ O.plain p (O.lit h) (O.root p) ∧
  O.cell q (O.lit h) (O.root p) = O.join (O.lit 0) (O.lit 0) ∧
  ∀ x, ¬x = O.root p →
    (O.gate p h (O.root p) x → O.shift (O.floor p) (O.load p (O.lit h) (O.root p))
      (O.cell p (O.lit h) x) (O.cell q (O.lit h) x)) ∧
    (¬O.gate p h (O.root p) x → O.cell q (O.lit h) x = O.cell p (O.lit h) x)

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem twinUp2 (v : Twin x a) : Twin (fun i : Val fullModel (N::N::B) => x (tl (tl i)))
    (fun i : Val M (N::N::B) => a (tl (tl i))) := v.up.up

theorem twinUp3 (v : Twin x a) : Twin (fun i : Val fullModel (N::N::N::B) => x (tl (tl (tl i))))
    (fun i : Val M (N::N::N::B) => a (tl (tl (tl i)))) := v.up.up.up

macro "site_rule " e:ident : tactic =>
  `(tactic| first
    | assumption
    | apply Law.neg | apply Value.eq | apply twinUp3 | apply twinUp2
    | apply Bridge.cell $e
    | apply Bridge.gate $e
    | apply Bridge.on $e
    | table_rule $e)

theorem Bridge.sameOff (e : Bridge L J) (h : Nat) : Rel2 (L.sameOff h) (J.sameOff h) := by
  intro _ _ _ _ _ _ _
  unfold Ops.sameOff layout root
  repeat' site_rule e

theorem Bridge.shift (e : Bridge L J)
    (i : Value x a) (j : Value y b) (k : Value z c) (l : Value t d) :
    Law (fun v => L.shift (x v) (y v) (z v) (t v))
        (fun v => J.shift (a v) (b v) (c v) (d v)) := by
  unfold Ops.shift
  repeat' site_rule e

theorem Bridge.bare (e : Bridge L J) (h : Nat) : Rel2 (L.bare h) (J.bare h) := by
  intro _ _ _ _ _ u v
  apply Law.and (e.sameOff h u v)
  unfold floor root load
  repeat' site_rule e

theorem Bridge.lift (e : Bridge L J) (h : Nat) : Rel2 (L.lift h) (J.lift h) := by
  intro _ _ _ _ _ u v
  apply Law.and (e.sameOff h u v)
  unfold floor root load plain flag
  repeat' first | apply e.shift | site_rule e

end Arithmetic
#print axioms Arithmetic.Bridge.bare
#print axioms Arithmetic.Bridge.lift

end IHMS2.Internal.Chart
