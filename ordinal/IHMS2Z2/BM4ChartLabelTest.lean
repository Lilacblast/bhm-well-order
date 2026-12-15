import IHMS2Z2.BM4ChartColumnExits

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

def classified (w h : Nat) (S : D → Prop) (f : D → D → D) (p : D) :=
  S (O.geo h p) → O.plain p (O.lit h) (O.root p) →
  ∀ x q n, O.exit p h x → ¬ O.rises p h (O.root p) x →
    S (O.geo h q) → S (O.track h (O.point p x) q n) →
      O.firstReturn h p x ∨ O.headBefore (min w (h+1)) f q p

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem Bridge.positiveBase (e : Bridge L J) (h) (v : Value x a) :
    Law (fun i => L.plain (x i) (L.lit h) (L.root (x i)))
      (fun i => J.plain (a i) (J.lit h) (J.root (a i))) :=
  (e.one.app (e.cell v (e.lit h) (e.two.app v))).eq (e.lit 0)

theorem Bridge.classified (e : Bridge L J) (w h)
    {f : Nat → Nat → Nat} {g : Num M → Num M → Num M} (r : BinaryFn f g)
    {S : Nat → Prop} {T : Num M → Prop} (v : Rel1 S T) :
    Rel1 (L.classified w h S f) (J.classified w h T g) := by
  intro _ _ _ u
  apply Law.imp (v.app (e.node 2 h u.value))
  apply Law.imp (e.positiveBase h u.value)
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp ((e.exit h).app u.up.up.up.value Value.top.up.up)
  apply Law.imp (e.rises h u.up.up.up.value (e.two.app u.up.up.up.value) Value.top.up.up).neg
  apply Law.imp (v.app (e.node 2 h Value.top.up))
  apply Law.imp (v.app (e.node 4 h (e.join.app (e.point u.up.up.up.value Value.top.up.up)
    (e.join.app Value.top.up Value.top))))
  exact ((e.firstReturn h).app u.up.up.up.value Value.top.up.up).or
    ((e.headBefore (min w (h+1)) r).app Value.top.up u.up.up.up.value)


namespace Board
variable {K : Tables} {w : Nat} (b : Board M K w)


theorem atHorizontal {p h} (t : K.HorizontalLaw w h p) :
    K.ops.classified w h b.code (K.stream w 0) p := by
  intro u v x q n a l g m
  exact K.shallowExit (b.geom h _ u) (b.geom h _ g) (b.marked h _ _ _ m) v a t l

theorem returnSame (d : 0 < w) (h) : ∀ p x q n, b.ok (b.ops.geo h p) → b.ok (b.ops.geo h q) →
    b.ok (b.ops.track h (b.ops.point p x) q n) → b.ops.plain p (b.ops.lit h) (b.ops.root p) →
    b.ops.revisit h p x → b.ops.agrees (b.stream d 0) p q (b.ops.lit (min w (h+1))) := by
  have t : ∀ p x q n, b.code (K.ops.geo h p) → b.code (K.ops.geo h q) →
    b.code (K.ops.track h (K.ops.point p x) q n) → K.ops.plain p (K.ops.lit h) (K.ops.root p) →
    K.ops.revisit h p x → K.ops.agrees (K.stream w 0) p q (K.ops.lit (min w (h+1))) :=
    fun p x q n r s t => K.returnColumn (b.geom h p r) (b.geom h q s)
      (b.marked h (K.ops.point p x) q n t)
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 2 h Value.top.up.up.up))
  apply Law.imp (b.proof.app (e.node 2 h Value.top.up))
  apply Law.imp (b.proof.app (e.node 4 h
    (e.join.app (e.point Value.top.up.up.up Value.top.up.up) (e.join.app Value.top.up Value.top))))
  apply Law.imp (e.positiveBase h Value.top.up.up.up)
  apply Law.imp ((e.revisit h).app Value.top.up.up.up Value.top.up.up)
  exact e.agrees (b.streams d 0) Value.top.up.up.up Value.top.up (e.lit (min w (h+1)))

end Board

end Arithmetic
#print axioms Arithmetic.Bridge.classified
#print axioms Arithmetic.Board.atHorizontal
#print axioms Arithmetic.Board.returnSame

end IHMS2.Internal.Chart
