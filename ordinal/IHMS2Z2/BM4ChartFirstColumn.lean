import IHMS2Z2.BM4ChartRangeTransport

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

def headBefore (w : Nat) (f : D → D → D) (p q : D) :=
  ∃ j, O.lt j (O.lit w) ∧ O.agrees f p q j ∧ O.prior (f p j) (f q j)

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem Bridge.headBefore (e : Bridge L J) (w)
    {f : Nat → Nat → Nat} {g : Num M → Num M → Num M} (r : BinaryFn f g) :
    Rel2 (L.headBefore w f) (J.headBefore w g) := by
  intro _ _ _ _ _ u v
  apply Law.ex
  apply Law.and (e.lt.app Value.top (e.lit w))
  apply Law.and (e.agrees r u.up.value v.up.value Value.top)
  exact e.prior.app (r.app u.up.value Value.top) (r.app v.up.value Value.top)

open IHMS2.Copies IHMS2.Marked IHMS2.Field IHMS2.Field.Letter IHMS2.Spine IHMS2.Link

namespace Tables
variable (K : Tables)
variable {p q i j k h l w x y z n r : Nat}

theorem streamRoot (p) (v : j < w) :
    K.stream w 0 p j = K.symbol (K.T p j (K.ops.root p)) := by
  have e : K.ops.addr w j 0 = j := by change j+0*w=j;simp
  have r := K.streamAt 0 p 0 v
  rw [e,rawGE (Nat.zero_le _),Nat.add_zero] at r
  exact r

theorem headsEq (a : ∀ j, j < w → K.T p j (K.ops.root p) = K.T q j (K.ops.root q)) :
    K.ops.agrees (K.stream w 0) p q (K.ops.lit w) := by
  intro j l
  change j < w at l
  rw [K.streamRoot _ l,K.streamRoot _ l,a j l]

theorem headsLt (l : j < w)
    (a : ∀ i, i < j → K.T p i (K.ops.root p) = K.T q i (K.ops.root q))
    (g : lt (K.T p j (K.ops.root p)) (K.T q j (K.ops.root q))) :
    K.ops.headBefore w (K.stream w 0) p q := by
  refine ⟨j,l,?_,?_⟩
  · intro i f
    have t := Nat.lt_trans f l
    rw [K.streamRoot _ t,K.streamRoot _ t,a i f]
  rw [K.streamRoot _ l,K.streamRoot _ l,K.symbolLt]
  exact g

theorem columnMatch (t : K.Track w h (K.ops.point p x) q n)
    (j : Nat) (l : h ≤ j) : K.T q j (K.ops.root q) = K.T p j x := by
  have u := (K.chart t).2.2.2
  have v := relEqual (E:=K.E w (K.ops.point p x)) (T:=K.T (K.ops.point p x))
    (U:=K.T q) (k:=h) (s:=n) (r:=K.ops.root (K.ops.point p x)) u (onTree.mp u.root) j l
  rw [t.root,v,K.pointT,K.pointR]

end Tables

end Arithmetic
#print axioms Arithmetic.Bridge.headBefore
#print axioms Arithmetic.Tables.streamRoot
#print axioms Arithmetic.Tables.headsEq
#print axioms Arithmetic.Tables.headsLt
#print axioms Arithmetic.Tables.columnMatch

end IHMS2.Internal.Chart
