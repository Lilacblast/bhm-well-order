import IHMS2Z2.BM4ChartGeometrySoundness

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

theorem beginLift (s : K.Start w p) (l : K.ops.lift 0 p q) :
    K.Geo w 1 q ∧ K.Track w 1 p q (K.ops.floor p) := by
  obtain ⟨e,r,t,_,g⟩ := (K.liftIff ..).mp l
  have old := K.origin p
  obtain ⟨o,pad,high,m,d,a⟩ := s
  have k := startRel m old o pad
  have c := stamp (r:=K.ops.root p) (h:=0) old o
  have u := K.sameLayout e w
  constructor
  · rw [Geo,u,g,t,←r]
    exact ⟨⟨c.1,c.2,pad.moveBlank high,m.2.2,Nat.zero_lt_succ _,high,k.1,
      startSiblings old o pad high m.1 d,fun _ _ _ => False.elim (by omega),
      fun _ _ _ => False.elim (by omega)⟩,a.moveShape m.1⟩
  refine ⟨Nat.zero_lt_succ _,high,u,r.symm,?_⟩
  rw [ctx,ctx,u,g,t]
  exact ⟨Nat.le_refl _,Nat.le_succ _,fun _ _ => rfl,k.2⟩

theorem advance (f : K.Geo w h p) (d : K.Ready w h p) (l : K.ops.lift h p q) :
    K.Geo w (h+1) q ∧ K.Track w (h+1) p q (K.ops.floor p) := by
  obtain ⟨e,r,t,_,g⟩ := (K.liftIff ..).mp l
  have u := K.sameLayout e w
  obtain ⟨v,z⟩ := f.1.lift d.high d.active.1 d.law
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    (Nat.le_refl _)
  constructor
  · rw [Geo,u,g,t,←r]
    exact ⟨v,f.2.moveShape d.active.1⟩
  refine ⟨Nat.zero_lt_succ _,d.high,u,r.symm,?_⟩
  rw [ctx,ctx,u,g,t];exact z

theorem validLift (w h) : respects (K.ops.fromLift h) (K.holds w) := by
  intro z d
  simp only [Ops.fromLift,K.hb,K.hg,K.hr] at d
  rcases d with ⟨p,q,s,l,rfl|rfl⟩|⟨p,q,f,d,l,rfl|rfl⟩
  · exact (K.hg ..).mpr (K.beginLift s l).1
  · exact (K.ht ..).mpr (K.beginLift s l).2
  · exact (K.hg ..).mpr (K.advance f d l).1
  exact (K.ht ..).mpr (K.advance f d l).2

theorem validUp (w h) : respects (K.ops.upward h) (K.holds w) := by
  intro z d
  simp only [Ops.upward,K.hr,K.ht] at d
  obtain ⟨p,q,r,a,b,l,t,u,rfl⟩ := d
  rw [K.ht]
  refine ⟨u.low,u.high,u.layout.trans t.layout,u.root.trans t.root,?_⟩
  have v := u.fits
  rw [t.root] at v
  exact t.fits.raise v (nestedTree ..) u.high (freshTree (l.stock.higher t.fits.1))

theorem validAcross (w h) : respects (K.ops.across h) (K.holds w) := by
  intro z d
  simp only [Ops.across,K.ht,K.supportIff w] at d
  obtain ⟨p,q,r,a,b,x,l,m,u,rfl⟩ := d
  rw [K.ht]
  refine ⟨l.low,l.high,?_,?_,?_⟩
  · rw [u.layout,pointE,pointE,l.layout]
  · rw [u.root,pointR,pointR]
  rw [pointC,pointR]
  have v := u.fits
  rw [pointC,pointR] at v
  exact l.fits.comp v (nestedTree ..) l.high (onTree.mpr m)

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.validLift
#print axioms Arithmetic.Tables.validUp
#print axioms Arithmetic.Tables.validAcross

end IHMS2.Internal.Chart
