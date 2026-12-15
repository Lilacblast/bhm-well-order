import IHMS2Z2.BM4ChartHorizontalLaw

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

namespace Ops
variable (O : Ops D)

def rangeTest (h : Nat) (lt : D → D → Prop) (p : D) :=
  ∀ x y, O.firstReturn h p x → O.revisit h p y → O.earlierAt h p y x →
    (∀ z, O.earlierAt h p y z → ¬ lt (O.point p z) p) →
    lt (O.point p y) (O.point p x)

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem Bridge.rangeTest (e : Bridge L J) (h)
    {r : Nat → Nat → Prop} {s : Num M → Num M → Prop} (v : Rel2 r s) :
    Rel1 (L.rangeTest h r) (J.rangeTest h s) := by
  intro _ _ _ t
  apply Law.all
  apply Law.all
  apply Law.imp ((e.firstReturn h).app t.up.up.value Value.top.up)
  apply Law.imp ((e.revisit h).app t.up.up.value Value.top)
  apply Law.imp (readPair (e.earlierAt h) t.up.up.value Value.top Twin.top.up)
  apply Law.imp
  · apply Law.all
    apply Law.imp (readPair (e.earlierAt h) t.up.up.up.value Value.top.up Twin.top)
    exact (v.app (e.point t.up.up.up.value Value.top) t.up.up.up.value).neg
  exact v.app (e.point t.up.up.value Value.top) (e.point t.up.up.value Value.top.up)

open IHMS2.Copies IHMS2.Marked IHMS2.Field IHMS2.Spine IHMS2.Link

theorem Tables.rangeTest (K : Tables) {w h p} (l : K.HorizontalLaw w h p) :
    K.ops.rangeTest h (fun a b => Lex (K.text w h a) (K.text w h b)) p := by
  intro x y e s u v
  obtain ⟨a,t⟩ := (K.firstIff w ..).mp e
  obtain ⟨_,g,r⟩ := (K.revisitIff w ..).mp s
  have f := (K.visitFocus w e.1).mpr ⟨s,u⟩
  rw [K.revisitIff w,K.pointR,K.pointE,K.pointT] at f
  have m : K.Horizontal w h p (K.ops.root p) := by
    refine ⟨a.self,memLast ..,rfl,?_⟩
    intro z c k
    rw [Nat.le_antisymm (pathLimit c) k]
    exact Nat.le_refl _
  rw [K.pointText,K.pointText]
  apply l.range m ⟨a,t.1.1⟩ ⟨g,r.1⟩ t f.2.2 f.1
  intro z k b j
  have z' := Nat.lt_of_lt_of_le t.2.1 k.2
  have c : support (K.E w p) (K.T p) h (K.ops.root p) z :=
    ⟨g.1,j.1.1,Nat.lt_of_le_of_lt (pathLimit k.1) g.2.2⟩
  have d := v z ⟨(K.revisitIff w ..).mpr ⟨z',c,j⟩,b,(K.pathIff ..).mpr k.1⟩
  dsimp only at d
  rw [K.pointText] at d
  exact d

end Arithmetic
#print axioms Arithmetic.Bridge.rangeTest
#print axioms Arithmetic.Tables.rangeTest

end IHMS2.Internal.Chart
