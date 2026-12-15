import IHMS2Z2.BM4ChartObservationFacts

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

def Horizontal (w h p y : Nat) :=
  support (K.E w p) (K.T p) h (K.ops.root p) y ∧
  SameLevel (keys (K.T p)) h (K.ops.root p) y

def HorizontalLaw (w h p : Nat) :=
  Marked.Law (K.E w p) (K.T p) h (K.Horizontal w h p)

theorem originalLaw (v : K.Original w p) (t : K.Track w h p q n) :
    Marked.Law (K.E w q) (K.T q) h (support (K.E w q) (K.T q) h (K.ops.root q)) := by
  obtain ⟨_,_,A,g,d,e⟩ := v
  have z := (K.chart t).2.2.2
  rw [t.layout,t.root]
  apply sourceProjection (R:=A) (s:=n) g d t.low t.high
  rw [←e];exact z

theorem afterLaw (v : K.Ready w h p) (l : K.ops.root p < x)
    (s : K.ops.active p (h+1) x) (t : K.Track w h (K.ops.point p x) q n) :
    K.HorizontalLaw w h q := by
  have u := (K.supportIff w ..).mp s
  have c := relCarry (E:=K.E w (K.ops.point p x)) (T:=K.T (K.ops.point p x))
    (U:=K.T q) (k:=h) (s:=n) (r:=K.ops.root (K.ops.point p x)) (K.chart t).2.2.2 t.high
  have a := t.layout
  have b := t.root
  rw [K.pointE,K.pointT,K.pointR] at c
  rw [K.pointE] at a
  rw [K.pointR] at b
  let Z := fun y => support (K.E w p) (K.T p) h x y ∧
    support (K.E w p) (K.T p) (h+1) (K.ops.root p) y
  have k : Carry (K.E w p) (K.T p) (K.T q) h Z :=
    ⟨fun _ _ _ m g r => ⟨rootClosed _ _ _ _ m.1 g.1 r, closedSupport _ _ _ _ m.2 g.2 r⟩,
      fun _ _ m g => c.segmentEq m.1 g.1,
      ⟨c.height.choose,fun _ m => c.height.choose_spec _ m.1⟩,
      fun _ _ m g => c.tails m.1 g.1, fun _ _ m g => c.signs m.1 g.1⟩
  have law := k.transmit (v.law.small fun _ m => m.2)
  unfold HorizontalLaw Horizontal
  rw [a,b]
  apply law.small
  rintro y ⟨j,r⟩
  have f := K.sameSupport t y
  rw [K.supportIff w,K.supportIff w,K.pointE,K.pointR,K.pointT,a,b] at f
  have g := f.mpr j
  have eq := (c.same g.self g).mp r
  have z := pastMem.mpr ⟨u.2.1,l⟩
  rw [eq.pastEq] at z
  exact ⟨g,u.1,(pastMem.mp z).1,j.2.2⟩

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.originalLaw
#print axioms Arithmetic.Tables.afterLaw

end IHMS2.Internal.Chart
