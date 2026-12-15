import IHMS2Z2.BM4ChartObservationSizes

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

theorem visitTrack (t : K.Track w h p q n) (x) :
    K.ops.revisit h p x ↔ K.ops.revisit h q x := by
  have d := (K.chart t).2.2.2
  have c := relCarry (E:=K.E w p) (T:=K.T p) (U:=K.T q) (k:=h) (s:=n) (r:=K.ops.root p) d t.high
  have s := K.sameSupport t x
  rw [K.supportIff w,K.supportIff w] at s
  rw [K.revisitIff w,K.revisitIff w,←s,t.root]
  exact and_congr_right fun _ => and_congr_right fun a => (c.returns a.self a).symm

theorem earlierTrack (t : K.Track w h p q n) (u : K.ops.active p h y) (x) :
    K.ops.earlierAt h p y x ↔ K.ops.earlierAt h q y x := by
  rw [Ops.earlierAt,Ops.earlierAt,←K.visitTrack t,K.pathIff,K.pathIff]
  have c := relCarry (E:=K.E w p) (T:=K.T p) (U:=K.T q) (k:=h) (s:=n) (r:=K.ops.root p) (K.chart t).2.2.2 t.high
  exact and_congr_right fun a => and_congr_right fun _ =>
    (c.arc ((K.revisitIff w ..).mp a).2.1 ((K.supportIff w ..).mp u)).symm

theorem visitFocus (w : Nat) (t : K.ops.revisit h p x) :
    K.ops.revisit h (K.ops.point p x) y ↔
      K.ops.revisit h p y ∧ K.ops.earlierAt h p y x := by
  obtain ⟨l,a,g⟩ := (K.revisitIff w ..).mp t
  rw [K.revisitIff w,K.pointR,K.pointE,K.pointT,K.revisitIff w,Ops.earlierAt,K.pathIff]
  constructor
  · rintro ⟨r,b,f⟩
    refine ⟨⟨Nat.lt_trans l r,a.down b,⟨⟨transit g.1.1 f.1.1,g.1.2.1.trans f.1.2.1,?_⟩⟩⟩,t,r,b.2.1⟩
    intro z v e
    rcases Nat.le_total z x with m|m
    · exact g.1.2.2 z (comparable v f.1.1 m) e
    rw [g.1.2.1]
    exact f.1.2.2 _ v m
  rintro ⟨⟨_,b,f⟩,_,r,v⟩
  refine ⟨r,⟨a.next.1,v,b.2.2⟩,⟨⟨v,g.1.2.1.symm.trans f.1.2.1,?_⟩⟩⟩
  intro z k m
  rw [←g.1.2.1]
  exact f.1.2.2 _ k (Nat.le_trans (Nat.le_of_lt l) m)

theorem earlierSplit (w : Nat) (t : K.ops.firstReturn h p x)
    (s : K.ops.revisit h (K.ops.point p x) y) (z) :
    K.ops.earlierAt h p y z ↔ z = x ∨ K.ops.earlierAt h (K.ops.point p x) y z := by
  have f := ((K.visitFocus w t.1).mp s).2
  have m := (K.pathIff ..).mp f.2.2
  rw [Ops.earlierAt,Ops.earlierAt,K.pathIff,K.pathIff,K.pointT,K.visitFocus w t.1]
  constructor
  · rintro ⟨g,l,u⟩
    rcases Nat.lt_trichotomy z x with a|a|a
    · exact (t.2 z ⟨g,a,(K.pathIff ..).mpr (comparable u m (Nat.le_of_lt a))⟩).elim
    · exact .inl a
    exact .inr ⟨⟨g,t.1,a,(K.pathIff ..).mpr (comparable m u (Nat.le_of_lt a))⟩,l,u⟩
  rintro (rfl|⟨⟨g,_⟩,l,u⟩)
  · exact ⟨f.1,f.2.1,m⟩
  exact ⟨g,l,u⟩

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.visitTrack
#print axioms Arithmetic.Tables.earlierTrack
#print axioms Arithmetic.Tables.visitFocus
#print axioms Arithmetic.Tables.earlierSplit

end IHMS2.Internal.Chart
