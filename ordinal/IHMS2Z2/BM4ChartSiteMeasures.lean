import IHMS2Z2.BM4ChartAvailable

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


namespace Board
variable {K : Tables} {w : Nat} (b : Board M K w)


theorem measureLink (h) : ∀ p q a, b.ok (b.ops.track h p q a) →
    b.ops.mass p = b.ops.mass q ∧ b.ops.length w p = b.ops.length w q ∧
    b.ops.root p = b.ops.root q ∧ b.ops.width p = b.ops.width q := by
  have t : ∀ p q a, b.code (K.ops.track h p q a) →
      K.ops.mass p = K.ops.mass q ∧ K.ops.length w p = K.ops.length w q ∧
      K.ops.root p = K.ops.root q ∧ K.ops.width p = K.ops.width q := by
    intro p q a v
    have u := b.marked h p q a v
    have s : K.ops.span q = K.ops.span p := congrArg IHMS2.Marked.Layout.len u.layout
    have r : K.ops.width q = K.ops.width p := congrArg IHMS2.Marked.Layout.n u.layout
    unfold Ops.length Ops.mass
    rw [s,u.root,r]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 4 h
    (e.join.app Value.top.up.up (e.join.app Value.top.up Value.top))))
  unfold Ops.root Ops.width Ops.layout
  repeat' first | with_reducible apply e.mass | with_reducible apply e.length | site_rule e

theorem measureDrop (h) : ∀ p x, b.ok (b.ops.geo h p) → b.ops.active p h x →
    b.ops.lt (b.ops.root p) x →
      b.ops.lt (b.ops.mass (b.ops.point p x)) (b.ops.mass p) ∧
      b.ops.lt (b.ops.length w (b.ops.point p x)) (b.ops.length w p) := by
  have t : ∀ p x, b.code (K.ops.geo h p) → K.ops.active p h x →
      K.ops.lt (K.ops.root p) x →
        K.ops.lt (K.ops.mass (K.ops.point p x)) (K.ops.mass p) ∧
        K.ops.lt (K.ops.length w (K.ops.point p x)) (K.ops.length w p) := by
    intro p x k v l
    obtain ⟨g,a⟩ := b.geom h p k
    have u := (K.supportIff w ..).mp v
    have e : K.ops.span p x < K.ops.mass p := a.less (u.lower g.low) l
    have m : K.ops.mass (K.ops.point p x) = K.ops.span p x := by
      rw [Ops.mass,K.pointR,Ops.span,(K.pointAt p x).2.1]
      rfl
    rw [m]
    refine ⟨e,?_⟩
    unfold Ops.length
    rw [m]
    exact Nat.mul_lt_mul_of_pos_right e (Nat.lt_of_lt_of_le g.low g.high)
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 2 h Value.top.up))
  apply Law.imp ((e.active h).app Value.top.up Value.top)
  apply Law.imp (e.lt.app (e.two.app Value.top.up) Value.top)
  apply Law.and
  · exact e.lt.app (e.mass (e.point Value.top.up Value.top)) (e.mass Value.top.up)
  exact e.lt.app (e.length w (e.point Value.top.up Value.top)) (e.length w Value.top.up)

end Board

end Arithmetic
#print axioms Arithmetic.Board.measureLink
#print axioms Arithmetic.Board.measureDrop

end IHMS2.Internal.Chart
