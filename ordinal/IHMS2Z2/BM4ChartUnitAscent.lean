import IHMS2Z2.BM4ChartActualFacts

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

def unitAt (h : Nat) (p x : D) :=
  O.active p (h+1) x ∧ O.lt (O.root p) x ∧
  O.load p (O.lit h) x = O.next (O.load p (O.lit h) (O.root p))

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem Bridge.unitAt (e : Bridge L J) (h) : Rel2 (L.unitAt h) (J.unitAt h) := by
  intro _ _ _ _ _ p q
  have u := p.value
  have v := q.value
  exact ((e.active (h+1)).app u v).and ((e.lt.app (e.two.app u) v).and
    ((e.two.app (e.cell u (e.lit h) v)).eq
      (e.next.app (e.two.app (e.cell u (e.lit h) (e.two.app u))))))

open IHMS2.Copies IHMS2.Marked IHMS2.Spine IHMS2.Link
namespace Tables
variable (K : Tables) {w h p x y : Nat}

theorem unitIff (w h p x : Nat) : K.ops.unitAt h p x ↔
    support (K.E w p) (K.T p) (h+1) (K.ops.root p) x ∧ K.ops.root p < x ∧
      keys (K.T p) h x = keys (K.T p) h (K.ops.root p) + 1 := by
  rw [Ops.unitAt,K.supportIff w]
  apply and_congr_right
  intro a
  apply and_congr_right
  intro l
  have v := (Marked.gateIff (l:=l)).mp a.2.1
  have u := a.1 h (Nat.lt_succ_self h)
  rw [(K.readingKey (Nat.lt_trans u v.2)).2,(K.readingKey u).2]
  exact Nat.succ_inj.symm

theorem unitKid (a : K.ops.unitAt h p x) : K.ops.kid (h+1) p x := by
  obtain ⟨g,l,e⟩ := (K.unitIff 0 ..).mp a
  apply (K.kidIff 0 ..).mpr
  refine ⟨g,g.2.1,l,?_⟩
  rintro z ⟨s,t⟩ r
  rcases Nat.eq_or_lt_of_le t with j|j
  · exact j.symm
  have lo := insideRank g.2.1 (priorRows s (Nat.le_succ h)) j
  have hi := insideRank s (memLast _ _ _) r
  omega

theorem ascend (v : K.Ready w h p) (a : K.ops.kid h p x)
    (r : K.ops.rises p h (K.ops.root p) x) : K.ops.unitAt h p x := by
  have t := (K.risesIff ..).mp r
  have s := (K.kidIff w ..).mp a
  have z := K.kidExit a
  have u : support (K.E w p) (K.T p) (h+1) (K.ops.root p) x :=
    ⟨v.active.1,(Marked.gateIff (l:=z.1)).mpr ⟨(K.gateIff ..).mp z.2.2,t⟩,s.1.2.2⟩
  exact (K.unitIff w ..).mpr ⟨u,z.1,Nat.le_antisymm (v.law.rise v.active u s.2) t⟩

end Tables

end Arithmetic
#print axioms Arithmetic.Bridge.unitAt
#print axioms Arithmetic.Tables.unitIff
#print axioms Arithmetic.Tables.unitKid
#print axioms Arithmetic.Tables.ascend

end IHMS2.Internal.Chart
