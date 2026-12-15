import IHMS2Z2.BM4ChartUnitAscent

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

theorem unitVisit (a : K.ops.unitAt h p x)
    (s : K.ops.revisit h (K.ops.point p x) y) : K.ops.unitAt h p y := by
  obtain ⟨g,l,r⟩ := (K.unitIff 0 ..).mp a
  have t := (K.revisitIff 0 ..).mp s
  rw [K.pointR,K.pointE,K.pointT] at t
  have e := pastMem.mpr ⟨g.2.1,l⟩
  rw [t.2.2.1.pastEq] at e
  exact (K.unitIff 0 ..).mpr
    ⟨⟨g.1,(pastMem.mp e).1,t.2.1.2.2⟩,Nat.lt_trans l t.1,t.2.2.1.2.1.symm.trans r⟩

theorem unitExit (a : K.ops.unitAt h p x)
    (s : K.ops.exit (K.ops.point p x) h y) : K.ops.exit p h y := by
  obtain ⟨g,l,_⟩ := (K.unitIff 0 ..).mp a
  obtain ⟨u,v,z⟩ := s
  rw [K.pointR] at u
  rw [← show (K.E 0 (K.ops.point p x)).n = K.ops.width (K.ops.point p x) from rfl,K.pointE] at v
  have r := (K.gateIff ..).mp z
  rw [K.pointR,K.pointT] at r
  exact ⟨Nat.lt_trans l u,v,(K.gateIff ..).mpr (gateOfGate g.2.1 r u)⟩

theorem unitRepeat (a : K.ops.unitAt h p x)
    (s : K.ops.exit (K.ops.point p x) h y) (t : K.ops.rises p h (K.ops.root p) y)
    (u : ¬K.ops.rises p h x y) : K.ops.unitAt h p y := by
  obtain ⟨g,_,e⟩ := (K.unitIff 0 ..).mp a
  have r := K.unitExit a s
  have l := (K.risesIff ..).mp t
  have v := Nat.le_of_not_gt (fun j => u ((K.risesIff ..).mpr j))
  exact (K.unitIff 0 ..).mpr
    ⟨⟨g.1,(Marked.gateIff (l:=r.1)).mpr ⟨(K.gateIff ..).mp r.2.2,l⟩,r.2.1⟩,
      r.1,Nat.le_antisymm (e ▸ v) l⟩

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.unitVisit
#print axioms Arithmetic.Tables.unitExit
#print axioms Arithmetic.Tables.unitRepeat

end IHMS2.Internal.Chart
