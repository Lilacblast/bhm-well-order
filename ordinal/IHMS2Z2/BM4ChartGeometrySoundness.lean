import IHMS2Z2.BM4ChartGeometrySemantics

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

variable {u v a b : Nat} {I : Nat → Prop}

theorem validSource (s : ∀ p, I p → K.Original w p) (h) :
    respects (K.ops.fromSource w h I) (K.holds w) := by
  intro i d
  simp only [Ops.fromSource,K.hs] at d
  rcases d with ⟨p,l,rfl⟩|⟨p,x,c,l,rfl⟩|⟨p,c,rfl⟩|⟨p,c,u,v,rfl⟩
  · exact (K.hs ..).mpr (s p l)
  · apply (K.hs ..).mpr
    have e := (K.pointAt p x).2.1
    have g : K.ops.span (K.ops.point p x) = K.ops.span p := by
      funext z;rw [Ops.span,Ops.span,e]
    simp only [Original,pointR,pointT,g,Ops.width,e]
    exact ⟨c.1,l,c.2.2⟩
  · apply (K.hb ..).mpr
    obtain ⟨pos,fit,A,data,pad,t⟩ := c
    rw [Start,t]
    refine ⟨fun _ _ => trivial,pad,pos,supportedAt _ fit,?_,shapeSource data _⟩
    intro x y _ g l q
    exact rawSiblings (E:=K.E w p) data pad pos l g.2.2 q
  apply (K.hr ..).mpr
  obtain ⟨_,fit,A,data,pad,t⟩ := c
  refine ⟨u,v,?_,?_,?_⟩
  · rw [t];exact supportedAt _ fit
  · rw [t];exact fun _ _ => trivial
  rw [t]
  exact (sourceLaw (E:=K.E w p) data pad u (Nat.le_of_lt v)).small fun _ g => g.2.2

theorem validGeo (w h) : respects (K.ops.fromGeo h) (K.holds w) := by
  intro i d
  simp only [Ops.fromGeo,K.hg,K.supportIff w] at d
  rcases d with ⟨p,x,⟨f,t⟩,m,rfl⟩|⟨p,⟨f,t⟩,l,rfl|rfl⟩|⟨p,q,⟨f,t⟩,d,rfl⟩
  · rw [K.hb,Start,pointR,pointE,pointT,pointF]
    exact ⟨f.bound,f.pad,Nat.lt_of_lt_of_le f.low f.high,m.next,f.subSorted m,t.sub m⟩
  · exact (K.hg ..).mpr ⟨f.small l (Nat.le_succ h),t⟩
  · exact (K.hr ..).mpr ⟨l,f.high,f.active,f.bound,f.laws h l (Nat.lt_succ_self _)⟩
  obtain ⟨e,u,v,g⟩ := (K.bareIff ..).mp d
  rw [K.hg,Geo,K.sameLayout e,g,v,←u]
  exact ⟨uncoverStage f,uncoverShape f.low t⟩

theorem chart (d : K.Track w h p q a) :
    Fits w h a (env (K.E w p) (K.T p) (K.ops.floor p))
      (env (K.E w p) (K.T q) (K.ops.floor q)) (K.ops.root p) := by
  have g := d.fits
  rw [ctx,ctx,d.layout] at g
  exact g

theorem validReady (w h) : respects (K.ops.fromReady h) (K.holds w) := by
  intro z d
  simp only [Ops.fromReady,K.hr,K.hg,K.ht,K.supportIff w] at d
  rcases d with ⟨p,x,r,m,rfl⟩|⟨p,q,a,r,g,t,rfl⟩
  · rw [K.hr]
    refine ⟨r.low,r.high,?_,?_,?_⟩
    · rw [pointE,pointT,pointR];exact m.next
    · rw [pointT,pointF];exact r.stock
    rw [pointE,pointT,pointR]
    exact r.law.small fun _ v => m.down v
  rw [K.hr]
  refine ⟨r.low,r.high,?_,g.1.bound,?_⟩
  · rw [t.layout,t.root]
    exact ⟨inheritRegular (K.chart t) r.high r.active,memLast ..,r.active.2.2⟩
  rw [t.layout,t.root]
  exact inheritLaw (K.chart t) r.high r.active r.law

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.validSource
#print axioms Arithmetic.Tables.validGeo
#print axioms Arithmetic.Tables.validReady

end IHMS2.Internal.Chart
