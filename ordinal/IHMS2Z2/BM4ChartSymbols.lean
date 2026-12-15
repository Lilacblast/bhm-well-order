import IHMS2Z2.BM4ChartSiteActions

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

def sym (k : Nat) (i n : D) := O.join (O.lit k) (O.join i n)
def category (a : D) := O.one a
def index (a : D) := O.one (O.two a)
def payload (a : D) := O.two (O.two a)
def prior (a b : D) :=
  O.lt (O.category a) (O.category b) ∨
  O.category a = O.category b ∧
   (O.lt (O.index a) (O.index b) ∨
    O.index a = O.index b ∧ O.lt (O.payload a) (O.payload b))

def draw (u y : D) :=
  (O.one u = O.lit 0 ∧ y = O.sym 2 (O.lit 0) (O.two u)) ∨
  ∃ r, O.one u = O.next r ∧ y = O.sym 0 r (O.two u)

def recolor (b u y : D) :=
  (¬ O.one u = O.lit 0 ∧ O.draw u y) ∨
  (O.one u = O.lit 0 ∧
   ((¬ O.lt b (O.two u) ∧ y = O.sym 1 (O.lit 0) (O.two u)) ∨
    (O.lt b (O.two u) ∧ ∃ n, O.add b n = O.two u ∧ y = O.sym 2 (O.lit 0) n)))

def rel (v u y : D) :=
  (O.one v = O.lit 0 ∧ O.recolor (O.two v) u y) ∨
  (¬ O.one v = O.lit 0 ∧ O.recolor (O.lit 0) u y)

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem Bridge.prior (e : Bridge L J) : Rel2 L.prior J.prior := by
  intro B x y a b w v
  unfold Ops.prior category index payload
  repeat' site_rule e

theorem Bridge.draw (e : Bridge L J) : Rel2 L.draw J.draw := by
  intro B x y a b w v
  unfold Ops.draw sym
  repeat' site_rule e

theorem Bridge.recolor (e : Bridge L J)
    (u : Value x a) (v : Value y b) (w : Value z c) :
    Law (fun i => L.recolor (x i) (y i) (z i)) (fun i => J.recolor (a i) (b i) (c i)) := by
  have f := u.up
  have g := v.up
  have i := w.up
  unfold Ops.recolor sym
  repeat' first | with_reducible apply Rel2.app e.draw | site_rule e

theorem Bridge.rel (e : Bridge L J)
    (u : Value x a) (v : Value y b) (w : Value z c) :
    Law (fun i => L.rel (x i) (y i) (z i)) (fun i => J.rel (a i) (b i) (c i)) := by
  unfold Ops.rel
  repeat' first | with_reducible apply e.recolor | site_rule e

end Arithmetic
#print axioms Arithmetic.Bridge.rel
#print axioms Arithmetic.Bridge.prior

end IHMS2.Internal.Chart
