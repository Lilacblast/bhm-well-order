import IHMS2Z2.BM4ChartSiblingWindows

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

open IHMS2.Copies IHMS2.Marked IHMS2.Field IHMS2.Field.Letter
open IHMS2.Spine IHMS2.Link

namespace Tables
variable (K : Tables)
variable {p q i j k h l w x y z n r : Nat}

theorem readingKey (e : 0 < keys (K.T p) i x) :
    K.ops.plain p i x ∧ keys (K.T p) i x = K.ops.load p i x + 1 := by
  have u := (K.numberIff ..).mpr e
  refine ⟨u,?_⟩
  change K.one (K.ops.cell p i x) = 0 at u
  simp only [keys,T,letter,u,key]
  rfl

theorem siblingDepth (g : K.Geo w 1 p) (v : K.ops.kid 1 p x) :
    K.ops.plain p (K.ops.lit 0) x ∧ K.ops.load p (K.ops.lit 0) x = K.ops.lit 1 ∧
    K.ops.lt (K.ops.lit 0) (K.ops.span p x) ∧
    ∀ i, K.ops.lt (K.ops.lit 0) i → K.ops.lt i (K.ops.span p x) →
      K.ops.plain p (K.ops.lit 0) (K.ops.add x i) ∧
      K.ops.lt (K.ops.lit 1) (K.ops.load p (K.ops.lit 0) (K.ops.add x i)) := by
  obtain ⟨a,b⟩ := (K.kidIff w ..).mp v
  have keyX : keys (K.T p) 0 x = 2 := by
    rw [g.2.up g.1.active a.2.2 b]
    simp [keys,g.1.positive.base 0 Nat.zero_lt_one,key]
  have r := K.readingKey (p:=p) (i:=0) (x:=x) (by omega)
  have eq : K.ops.load p 0 x = 1 := Nat.succ.inj (r.2.symm.trans keyX)
  refine ⟨r.1,eq,g.2.mass a,?_⟩
  intro i s t
  have l : x < x+i := Nat.lt_add_of_pos_right s
  have k := (g.2.tree a (x+i)).mpr ⟨Nat.le_of_lt l,Nat.add_lt_add_left t x⟩
  have d := insideRank k.2.1 (memLast ..) l
  have y := K.readingKey (k.next.1 0 Nat.zero_lt_one)
  rw [keyX,y.2] at d
  exact ⟨y.1,Nat.lt_of_succ_lt_succ d⟩

theorem textPoint (w p x : Nat) :
    K.text w 0 (K.ops.point p x) = body (K.E w p) (K.T p) x := by
  rw [text,pointT,Ops.mass,pointR,Ops.span,(K.pointAt p x).2.1]
  rfl

theorem siblingOrder (g : K.Geo w 1 p) (v : K.ops.kid 1 p x) (u : K.ops.kid 1 p y)
    (l : K.ops.lt x y) :
    ¬ Lex (K.text w 0 (K.ops.point p x)) (K.text w 0 (K.ops.point p y)) := by
  obtain ⟨a,b⟩ := (K.kidIff w ..).mp v
  obtain ⟨c,d⟩ := (K.kidIff w ..).mp u
  rw [K.textPoint,K.textPoint]
  exact g.1.sorted a c l (b.pastEq.trans d.pastEq.symm)

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.siblingDepth
#print axioms Arithmetic.Tables.siblingOrder

end IHMS2.Internal.Chart
