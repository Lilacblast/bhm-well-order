import IHMS2Z2.BM4ChartLiftSoundness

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

theorem validBoth (w h) : respects (K.ops.bothBare h) (K.holds w) := by
  intro z d
  simp only [Ops.bothBare,K.ht] at d
  obtain ⟨p,q,a,u,v,t,l,r,rfl⟩ := d
  obtain ⟨e,m,_⟩ := (K.bareIff ..).mp l
  obtain ⟨f,n,_⟩ := (K.bareIff ..).mp r
  rw [K.ht]
  refine ⟨t.low,t.high,?_,?_,?_⟩
  · rw [K.sameLayout e,K.sameLayout f,t.layout]
  · rw [←m,←n,t.root]
  rw [K.bareC l,K.bareC r,←m,t.root]
  exact t.fits.removeBoth t.fits.2.2.2.root (nestedTree ..)

theorem validThrough (w h) : respects (K.ops.through h) (K.holds w) := by
  intro z d
  simp only [Ops.through,K.ht,K.supportIff w] at d
  obtain ⟨p,q,r,a,b,x,u,v,t,m,g,j,l,rfl⟩ := d
  obtain ⟨eu,ru,cu⟩ := K.bareAt g w
  obtain ⟨ev,rv,cv⟩ := K.bareAt j w
  rw [K.ht]
  refine ⟨t.low,t.high,by rw [l.layout,ev,eu,t.layout],by rw [l.root,ru,rv],?_⟩
  have y := t.fits.removeBoth (onTree.mpr m) (nestedTree ..)
  rw [←cu,←cv] at y
  have o := l.fits
  rw [rv] at o
  rw [ru]
  have k : On (K.ctx w u).tree (K.ops.root p) h x := by
    rw [cu]
    change On (untag (tree _ _) (spot x h)) _ _ _
    rw [untagOn (nestedTree ..) (spotOk (onTree.mpr m))]
    exact onTree.mpr m
  exact y.comp o (nestedTree ..) t.high k

theorem bareSheet (e : K.ops.bare i (K.ops.point p x) u) :
    K.T u = unveil (K.T p) (spot x i) ∧ K.ops.floor u = K.ops.floor p := by
  obtain ⟨_,_,a,b⟩ := (K.bareIff ..).mp e
  rw [b,a,pointT,pointR,pointF]
  exact ⟨rfl,rfl⟩

theorem validUndoBare (w h i) : respects (K.ops.undoBare h i) (K.holds w) := by
  intro z d
  simp only [Ops.undoBare,K.ht] at d
  obtain ⟨p,q,r,a,x,u,v,g,l,c,d,t,rfl⟩ := d
  obtain ⟨e,_,f,m⟩ := (K.bareIff ..).mp g
  obtain ⟨eu,ru,_⟩ := K.bareAt c w
  obtain ⟨ev,rv,_⟩ := K.bareAt d w
  obtain ⟨cu,fu⟩ := K.bareSheet c
  obtain ⟨cv,fv⟩ := K.bareSheet d
  rw [K.ht]
  refine ⟨t.low,t.high,by rw [t.layout,eu,ev,K.sameLayout e],by rw [t.root,ru,rv],?_⟩
  have y := t.fits
  rw [rv,ctx,ev,K.sameLayout e,cv,fv,f,m] at y
  rw [ru,ctx,eu,cu,fu]
  exact ((afterRoot (T:=K.T p) (h:=h) (show K.ops.root p < x from l)).mask (spot x i)).fits
    (E:=K.E w p) y

theorem validUndoLift (w h i) : respects (K.ops.undoLift h i) (K.holds w) := by
  intro z d
  simp only [Ops.undoLift,K.hg,K.hr,K.ht] at d
  obtain ⟨p,q,r,a,x,u,v,⟨y,_⟩,s,g,j,l,b,c,d,t,rfl⟩ := d
  obtain ⟨e,_,f,_,m⟩ := (K.liftIff ..).mp g
  obtain ⟨eu,ru,cu⟩ := K.bareAt c w
  obtain ⟨ev,rv,cv⟩ := K.bareAt d w
  rw [K.ht]
  refine ⟨t.low,t.high,by rw [t.layout,ev,eu,K.sameLayout e],by rw [t.root,ru,rv],?_⟩
  have old := t.fits
  rw [rv,cv,ctx,K.sameLayout e,m,f] at old
  rw [ru,cu,ctx]
  have low : keys (K.T p) i x ≤ keys (K.T p) i (K.ops.root p) :=
    Nat.le_of_not_lt (fun k => b ((K.smallerIff ..).mpr k))
  have reg := (s.active.lower (Nat.le_trans j (Nat.le_succ _))).1
  have same := stableSite (E:=K.E w p) y.origin y.bound y.pad reg l j s.high low
  exact ⟨Nat.le_trans (Nat.le_succ _) old.1,old.2.1,
    fun z k => old.2.2.1 z (same.zone ▸ k),same.pull old.2.2.2⟩

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.validBoth
#print axioms Arithmetic.Tables.validThrough
#print axioms Arithmetic.Tables.validUndoBare
#print axioms Arithmetic.Tables.validUndoLift

end IHMS2.Internal.Chart
