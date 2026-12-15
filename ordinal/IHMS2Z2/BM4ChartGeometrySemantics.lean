import IHMS2Z2.BM4ChartFiniteMoves
import IHMS2Z2.BM4ChartProjectionProgram
import BHM.BareGeometry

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

noncomputable def ctx (w p : Nat) := env (K.E w p) (K.T p) (K.ops.floor p)

def Original (w p : Nat) :=
  0 < w ∧ K.ops.root p < K.ops.width p ∧ ∃ A : Rows,
    BSource A (K.ops.width p) (K.ops.span p) ∧ Marked.blank (Marked.encode A) w ∧ K.T p = Marked.encode A

def Start (w p : Nat) :=
  stocked (K.T p) (K.ops.floor p) ∧ Marked.blank (K.T p) w ∧ 0 < w ∧
  support (K.E w p) (K.T p) 1 (K.ops.root p) (K.ops.root p) ∧
  Siblings (K.E w p) (K.T p) (K.ops.root p) ∧ Shape (K.E w p) (K.T p) (K.ops.root p)

def Geo (w h p : Nat) :=
  Stage IHMS2.Real.geometryOnly (K.E w p) (K.T p) (K.ops.floor p) h (K.ops.root p) ∧
  Shape (K.E w p) (K.T p) (K.ops.root p)

structure Ready (w h p : Nat) : Prop where
  low : 0 < h
  high : h < w
  active : support (K.E w p) (K.T p) (h+1) (K.ops.root p) (K.ops.root p)
  stock : stocked (K.T p) (K.ops.floor p)
  law : Marked.Law (K.E w p) (K.T p) h
    (support (K.E w p) (K.T p) (h+1) (K.ops.root p))

structure Track (w h p q a : Nat) : Prop where
  low : 0 < h
  high : h ≤ w
  layout : K.E w q = K.E w p
  root : K.ops.root q = K.ops.root p
  fits : Fits w h a (K.ctx w p) (K.ctx w q) (K.ops.root p)

def holds (w z : Nat) :=
  let h := K.one (K.two z)
  let t := K.two (K.two z)
  match K.one z with
  | 0 => K.Original w t
  | 1 => K.Start w t
  | 2 => K.Geo w h t
  | 3 => K.Ready w h t
  | 4 => K.Track w h (K.one t) (K.one (K.two t)) (K.two (K.two t))
  | _ => False

@[simp] theorem hs (w p) : K.holds w (K.ops.source p) ↔ K.Original w p := by
  simp [holds,Ops.source,Ops.node,ops,K.first,K.second]
@[simp] theorem hb (w p) : K.holds w (K.ops.beginAt p) ↔ K.Start w p := by
  simp [holds,Ops.beginAt,Ops.node,ops,K.first,K.second]
@[simp] theorem hg (w h p) : K.holds w (K.ops.geo h p) ↔ K.Geo w h p := by
  simp [holds,Ops.geo,Ops.node,ops,K.first,K.second]
@[simp] theorem hr (w h p) : K.holds w (K.ops.ready h p) ↔ K.Ready w h p := by
  simp [holds,Ops.ready,Ops.node,ops,K.first,K.second]
@[simp] theorem ht (w h p q a) : K.holds w (K.ops.track h p q a) ↔ K.Track w h p q a := by
  simp [holds,Ops.track,Ops.node,ops,K.first,K.second]

theorem sameLayout (d : K.ops.layout p = K.ops.layout q) (w) : K.E w q = K.E w p := by
  simp only [E,Ops.width,d]
  congr 1
  funext i
  rw [Ops.span,Ops.span,d]

@[simp] theorem pointE (w p x) : K.E w (K.ops.point p x) = K.E w p :=
  K.sameLayout (K.pointAt p x).2.1.symm w

@[simp] theorem pointR (p x) : K.ops.root (K.ops.point p x) = x := (K.pointAt p x).1
@[simp] theorem pointT (p x) : K.T (K.ops.point p x) = K.T p := (K.pointAt p x).2.2.2
@[simp] theorem pointF (p x) : K.ops.floor (K.ops.point p x) = K.ops.floor p := (K.pointAt p x).2.2.1
@[simp] theorem pointC (w p x) : K.ctx w (K.ops.point p x) = K.ctx w p := by
  simp only [ctx,pointE,pointT,pointF]

theorem bareC (a : K.ops.bare h p q) (w) :
    K.ctx w q = remove (K.ctx w p) (K.ops.root p) h := by
  obtain ⟨e,_,v,f⟩ := (K.bareIff ..).mp a
  have u : tree (K.E w p) (unveil (K.T p) (spot (K.ops.root p) h)) =
      untag (tree (K.E w p) (K.T p)) (spot (K.ops.root p) h) := by
    funext m; simp only [tree,untag,unveilJoin]
  simp only [ctx,K.sameLayout e w,f,v,env,remove,u]

theorem bareAt (a : K.ops.bare h (K.ops.point p x) q) (w) :
    K.E w q = K.E w p ∧ K.ops.root q = x ∧ K.ctx w q = remove (K.ctx w p) x h := by
  obtain ⟨e,u,_⟩ := (K.bareIff ..).mp a
  exact ⟨(K.sameLayout e _).trans (K.pointE ..),u.symm.trans (K.pointR ..),
    by rw [K.bareC a,pointR,pointC]⟩

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.ht
#print axioms Arithmetic.Tables.bareAt

end IHMS2.Internal.Chart
