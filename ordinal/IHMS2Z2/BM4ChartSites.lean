import IHMS2Z2.BM4ChartClauseSupport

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

def layout (p : D) := O.one (O.one p)
def width (p : D) := O.one (O.layout p)
def span (p x : D) := O.nth (O.two (O.layout p)) x
def floor (p : D) := O.one (O.two (O.one p))
def data (p : D) := O.two (O.two (O.one p))
def root (p : D) := O.two p
def point (p x : D) := O.join (O.one p) x
def make (e n t x : D) := O.join (O.join e (O.join n t)) x

/-- All addresses are physical. A zero flag denotes a number and a
    positive flag is one more than the local mark index. -/
def cell (p i x : D) := O.nth (O.data p) (O.join i x)
def flag (p i x : D) := O.one (O.cell p i x)
def load (p i x : D) := O.two (O.cell p i x)
def plain (p i x : D) := O.flag p i x = O.lit 0

def smaller (s t : D) :=
  O.one t = O.lit 0 ∧ (¬O.one s = O.lit 0 ∨ O.lt (O.two s) (O.two t))

def rises (p : D) (j : Nat) (x y : D) :=
  O.smaller (O.cell p (O.lit j) x) (O.cell p (O.lit j) y)

def On (p : D) : Nat → D → D → Prop
  | 0, x, z => O.lt x z ∨ x = z
  | h+1, x, z => On p h x z ∧ ∀ y, On p h y z → O.lt x y → O.rises p h x y

def gate (p : D) (j : Nat) (x z : D) :=
  O.On p j x z ∧ ∀ y, O.On p j y z → O.lt x y → O.lt y z → O.rises p j x y

def exit (p : D) (j : Nat) (z : D) :=
  O.lt (O.root p) z ∧ O.lt z (O.width p) ∧ O.gate p j (O.root p) z

def active (p : D) (h : Nat) (z : D) :=
  (∀ i, O.lt i (O.lit h) → O.plain p i (O.root p)) ∧
    O.On p h (O.root p) z ∧ O.lt z (O.width p)

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem Bridge.cell (e : Bridge L J) (v : Value x a) (u : Value y b) (f : Value z c) :
    Value (fun i => L.cell (x i) (y i) (z i)) (fun i => J.cell (a i) (b i) (c i)) :=
  e.nth.app (e.two.app (e.two.app (e.one.app v))) (e.join.app u f)

theorem Bridge.rises (e : Bridge L J) (h : Nat) (v : Value x a) (u : Value y b) (f : Value z c) :
    Law (fun i => L.rises (x i) h (y i) (z i)) (fun i => J.rises (a i) h (b i) (c i)) := by
  unfold Ops.rises smaller
  repeat' first | assumption | apply Law.neg | apply e.cell | table_rule e

theorem Bridge.on (e : Bridge L J) (h : Nat) (v : Value x a) (u : Value y b) (f : Value z c) :
    Law (fun i => L.On (x i) h (y i) (z i)) (fun i => J.On (a i) h (b i) (c i)) := by
  induction h generalizing B with
  | zero =>
    simp only [On]
    exact (e.lt.app u f).or (u.eq f)
  | succ j ih =>
    simp only [On]
    apply Law.and (ih v u f)
    apply Law.all
    exact (ih v.up Value.top f.up).imp
      ((e.lt.app u.up Value.top).imp (e.rises j v.up u.up Value.top))

theorem Bridge.gate (e : Bridge L J) (h : Nat) (v : Value x a) (u : Value y b) (f : Value z c) :
    Law (fun i => L.gate (x i) h (y i) (z i)) (fun i => J.gate (a i) h (b i) (c i)) := by
  unfold Ops.gate
  apply Law.and (e.on h v u f)
  apply Law.all
  exact (e.on h v.up Value.top f.up).imp ((e.lt.app u.up Value.top).imp
    ((e.lt.app Value.top f.up).imp (e.rises h v.up u.up Value.top)))

theorem Bridge.exit (e : Bridge L J) (h : Nat) :
    Rel2 (fun p z => L.exit p h z) (fun p z => J.exit p h z) := by
  intro _ _ _ _ _ _ _
  unfold Ops.exit root width layout
  repeat' first | apply e.gate | table_rule e

theorem Bridge.active (e : Bridge L J) (h : Nat) :
    Rel2 (fun p z => L.active p h z) (fun p z => J.active p h z) := by
  intro _ _ _ _ _ _ _
  unfold Ops.active plain flag root width layout
  repeat' first | apply e.cell | apply e.on | table_rule e

end Arithmetic
#print axioms Arithmetic.Bridge.active
#print axioms Arithmetic.Bridge.exit

end IHMS2.Internal.Chart
