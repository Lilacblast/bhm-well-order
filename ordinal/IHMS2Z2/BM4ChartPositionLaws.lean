import IHMS2Z2.BM4ChartLiftLevel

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

theorem pullExit (h p x y) (g : K.ops.active p (h+1) x)
    (d : K.ops.exit (K.ops.point p x) h y) : K.ops.exit p h y := by
  have t := (K.supportIff (h+1) ..).mp g
  have v := (K.gateIff ..).mp d.2.2
  have l := d.1
  rw [K.pointT,K.pointR] at v
  rw [K.pointR] at l
  exact ⟨Nat.lt_of_le_of_lt (pathLimit t.2.1) l,
    by rw [Ops.width,← (K.pointAt p x).2.1]; exact d.2.1,
    (K.gateIff ..).mpr (gateOfGate t.2.1 v l)⟩

theorem atCell (b : K.Track w h p q n) (v : K.ops.active p h x) (l : h ≤ j) :
    K.ops.cell p j x = K.ops.cell q j x := by
  have t := relEqual (K.chart b).2.2.2 ((K.supportIff w ..).mp v) j l
  exact (K.same ..).mp t.symm

theorem trackedExit (b : K.Track w h p q n) (d : K.ops.exit q h x) :
    K.ops.exit p h x ∧ K.ops.active p h x := by
  have t : x < (K.E w p).n := by rw [← b.layout]; exact d.2.1
  have l := d.1
  have e := (K.gateIff ..).mp d.2.2
  rw [b.root] at l e
  have u := (gateRel (K.chart b).2.2.2 b.high t).mp e
  have g := onTree.mp (K.chart b).2.2.2.root
  exact ⟨⟨l,t,(K.gateIff ..).mpr u⟩,(K.supportIff w ..).mpr ⟨g.1,u.1,t⟩⟩

theorem originalPlain (t : K.Original w p) (j x) : K.ops.plain p j x := by
  obtain ⟨_,_,A,_,_,e⟩ := t
  rw [K.numberIff,e]
  exact Nat.zero_lt_succ _

theorem lowerActive (h p x) (g : K.ops.active p (h+1) x) : K.ops.active p h x :=
  (K.supportIff h ..).mpr (((K.supportIff h ..).mp g).lower (Nat.le_succ h))

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.pullExit
#print axioms Arithmetic.Tables.atCell
#print axioms Arithmetic.Tables.trackedExit
#print axioms Arithmetic.Tables.originalPlain

end IHMS2.Internal.Chart
