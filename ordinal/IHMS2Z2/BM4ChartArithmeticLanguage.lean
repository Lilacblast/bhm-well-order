import IHMS2Z2.BM4ChartRuleTransfer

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

/-- Common arithmetic for finite tables. All row indices used as parameters
    are external. Every column, ticket and layout index is internal. -/
structure Ops (D : Type) where
  lit : Nat → D
  lt : D → D → Prop
  add : D → D → D
  mul : D → D → D
  next : D → D
  join : D → D → D
  one : D → D
  two : D → D
  nth : D → D → D

def standard (L : Ops Nat) :=
  L.lit = id ∧ L.lt = (· < ·) ∧ L.add = (· + ·) ∧ L.mul = (· * ·) ∧ L.next = Nat.succ

noncomputable def Arith (M : Structure.{0,0,0,0} sig)
    (j : Num M → Num M → Num M) (l r : Num M → Num M)
    (nth : Num M → Num M → Num M) : Ops (Num M) :=
  ⟨numeral M,below,plus,times,succ,j,l,r,nth⟩

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

structure Bridge (L : Ops Nat) (J : Ops (Num M)) : Prop where
  lit : ∀ n, ∀ {B}, Value (fun _ : Val fullModel B => L.lit n) (fun _ : Val M B => J.lit n)
  lt : Rel2 L.lt J.lt
  add : BinaryFn L.add J.add
  mul : BinaryFn L.mul J.mul
  next : Unary L.next J.next
  join : BinaryFn L.join J.join
  one : Unary L.one J.one
  two : Unary L.two J.two
  nth : BinaryFn L.nth J.nth

theorem bridge {j : Num M → Num M → Num M} {l r : Num M → Num M}
    {nth : Num M → Num M → Num M} (a : standard L)
    (b : BinaryFn L.join j) (u : Unary L.one l)
    (v : Unary L.two r) (k : BinaryFn L.nth nth) :
    Bridge L (Arith M j l r nth) := by
  refine ⟨?_,?_,?_,?_,?_,b,u,v,k⟩
  · intro n B
    rw [a.1]
    exact (Twin.lit n).value
  · rw [a.2.1]
    intro _ _ _ _ _ e f
    exact e.lt f
  · rw [a.2.2.1]
    intro _ _ _ _ _ _ _ e f g
    exact (e.plus f).eq g
  · rw [a.2.2.2.1]
    intro _ _ _ _ _ _ _ e f g
    exact (e.mul f).eq g
  rw [a.2.2.2.2]
  intro _ _ _ _ _ e f
  exact e.next.eq f

macro "table_rule " d:ident : tactic =>
  `(tactic| first
    | apply Law.iff | apply Law.imp | apply Law.neg | apply Law.all | apply Law.ex
    | apply Law.and | apply Law.or | apply Value.eq
    | apply Rel2.app (Bridge.lt $d)
    | apply Bridge.lit $d
    | apply BinaryFn.app (Bridge.join $d)
    | apply BinaryFn.app (Bridge.add $d)
    | apply BinaryFn.app (Bridge.mul $d)
    | apply BinaryFn.app (Bridge.nth $d)
    | apply Unary.app (Bridge.next $d)
    | apply Unary.app (Bridge.one $d)
    | apply Unary.app (Bridge.two $d)
    | apply Value.top | apply Twin.value | apply Twin.top | apply Twin.up | assumption)

def Ops.bit (O : Ops D) (c i : D) := O.nth c i = O.lit 1

def Ops.fact (O : Ops D) (r : Rule D) := forced O.lt O.bit r

theorem Bridge.bit (d : Bridge L J) : Rel2 L.bit J.bit := by
  intro _ _ _ _ _ _ _
  unfold Ops.bit
  repeat' table_rule d

theorem Bridge.fact (d : Bridge L J) (a : standard L) (b : J.lt = below)
    {r : Rule Nat} {s : Rule (Num M)} (p : FiniteLaw L.bit J.bit r s) :
    Rel1 (L.fact r) (J.fact s) := by
  unfold Ops.fact
  rw [a.2.1,b]
  exact forcedLaw d.bit p

end Arithmetic
#print axioms Arithmetic.bridge
#print axioms Arithmetic.Bridge.fact

end IHMS2.Internal.Chart
