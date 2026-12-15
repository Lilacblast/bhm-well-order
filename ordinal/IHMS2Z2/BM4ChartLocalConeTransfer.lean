import IHMS2Z2.BM4ChartEchoMeaning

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


open IHMS2.Copies IHMS2.Marked IHMS2.Field IHMS2.Link
theorem Tables.signAtRoot (K : Tables) {w h p q a x} (t : K.Track w h p q a)
    (m : K.ops.active p h x) :
    Lex (K.text w h (K.ops.point p x)) (K.text w h p) ↔
    Lex (K.text w h (K.ops.point q x)) (K.text w h q) := by
  have b := (K.supportIff w ..).mp m
  have r := ((relLevel (K.chart t).2.2.2 t.high b.self).sign x b).2
  rw [K.pointText,K.pointText,t.layout]
  change Lex _ ((view (K.E w p) (K.T p)).cone h (K.ops.root p)) ↔
    Lex _ ((view (K.E w q) (K.T q)).cone h (K.ops.root q))
  rw [t.layout,t.root]
  exact r

theorem Tables.rootRead (K : Tables) {w h p i} (g : K.Geo w h p)
    (v : K.ops.lt i (K.ops.length w p)) :
    K.stream w h p i = K.stream w 0 p i := by
  have l : i / w < K.ops.mass p := (Nat.div_lt_iff_lt_mul
    (show 0 < w from Nat.lt_of_lt_of_le g.1.low g.1.high)).mpr v
  unfold Tables.stream Tables.letters strand
  rw [g.1.positive.recover l,rawGE (Nat.zero_le _)]

theorem readPair {r : Nat → Nat → Nat → Prop} {s : Num M → Num M → Num M → Prop}
    {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}
    (d : Rel3 r s) (u : Value x a) (v : Value y b) (t : Twin z c) :
    Mirror.Law (fun i => r (x i) (y i) (z i)) (fun i => s (a i) (b i) (c i)) :=
  u.two v (r:=fun i l k => r l k (z i)) (s:=fun i l k => s l k (c i))
    (d Twin.top.up Twin.top t.up.up)

namespace Board
variable {K : Tables} {w : Nat} (b : Board M K w)


theorem echoLaw (d : 0 < w) (h) : ∀ p q a x, b.ok (b.ops.track h p q a) →
    b.ops.active p h x →
    b.ops.echoes w h (b.stream d h) (b.ops.point p x) (b.ops.point q x) a := by
  have s : ∀ p q a x, b.code (K.ops.track h p q a) → K.ops.active p h x →
      K.ops.echoes w h (K.stream w h) (K.ops.point p x) (K.ops.point q x) a :=
    fun p q a _ t => K.echoed (b.marked h p q a t)
  have e := b.link
  refine transfer b.trueNat ?_ s
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 4 h
    (e.join.app Value.top.up.up.up (e.join.app Value.top.up.up Value.top.up))))
  apply Law.imp ((e.active h).app Value.top.up.up.up Value.top)
  exact readPair (e.echoes w h (b.streams d h)) (e.point Value.top.up.up.up Value.top)
    (e.point Value.top.up.up Value.top) Twin.top.up

theorem signLaw (d : 0 < w) (h) : ∀ p q a x, b.ok (b.ops.track h p q a) →
    b.ops.active p h x →
    (b.strict d h (b.ops.point p x) p ↔ b.strict d h (b.ops.point q x) q) := by
  have s : ∀ p q a x, b.code (K.ops.track h p q a) → K.ops.active p h x →
      (Lex (K.text w h (K.ops.point p x)) (K.text w h p) ↔
       Lex (K.text w h (K.ops.point q x)) (K.text w h q)) :=
    fun p q a _ t => K.signAtRoot (b.marked h p q a t)
  have e := b.link
  refine transfer b.trueNat ?_ s
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 4 h
    (e.join.app Value.top.up.up.up (e.join.app Value.top.up.up Value.top.up))))
  apply Law.imp ((e.active h).app Value.top.up.up.up Value.top)
  exact ((b.strictLaw d h).app (e.point Value.top.up.up.up Value.top) Value.top.up.up.up).iff
    ((b.strictLaw d h).app (e.point Value.top.up.up Value.top) Value.top.up.up)

theorem rootRead (d : 0 < w) (h) : ∀ p i, b.ok (b.ops.geo h p) →
    b.ops.lt i (b.ops.length w p) → b.stream d h p i = b.stream d 0 p i := by
  have s : ∀ p i, b.code (K.ops.geo h p) → K.ops.lt i (K.ops.length w p) →
      K.stream w h p i = K.stream w 0 p i :=
    fun p _ v => K.rootRead (b.geom h p v)
  have e := b.link
  refine transfer b.trueNat ?_ s
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 2 h Value.top.up))
  apply Law.imp (e.lt.app Value.top (e.length w Value.top.up))
  exact ((b.streams d h).app Value.top.up Value.top).eq
    ((b.streams d 0).app Value.top.up Value.top)

end Board
end Arithmetic
#print axioms Arithmetic.Board.echoLaw
#print axioms Arithmetic.Board.signLaw
#print axioms Arithmetic.Board.rootRead

end IHMS2.Internal.Chart
