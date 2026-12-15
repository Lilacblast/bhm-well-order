import IHMS2Z2.BM4ChartPhysicalActions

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

theorem liftIff (h p q) : K.ops.lift h p q ↔
    K.ops.layout p = K.ops.layout q ∧ K.ops.root p = K.ops.root q ∧
    K.ops.floor q = K.ops.floor p + 1 ∧ 0 < keys (K.T p) h (K.ops.root p) ∧
    K.T q = move (K.T p) h (K.ops.root p) (K.ops.floor p) := by
  unfold Ops.lift Ops.sameOff
  simp only [show K.ops.lit h = h from rfl,K.gateIff,K.shiftIff]
  constructor
  · rintro ⟨⟨a,b,c⟩,d,l,e,f⟩
    refine ⟨a,b,d,(K.numberIff ..).mp l,?_⟩
    funext i x
    by_cases m : i = h
    · subst i
      rw [move,if_pos rfl]
      by_cases u : x = K.ops.root p
      · subst x
        rw [if_pos rfl,T,e]
        exact K.atNumber 0
      rw [if_neg u,K.plainLevel l]
      split
      · exact (f _ u).1 ‹_›
      · exact congrArg _ ((f _ u).2 ‹_›)
    rw [move,if_neg m,T,T,c _ _ m]
  rintro ⟨a,b,d,l,e⟩
  have f (i x) : K.T q i x = move (K.T p) h (K.ops.root p) (K.ops.floor p) i x := by rw [e]
  have t := (K.numberIff ..).mpr l
  refine ⟨⟨a,b,fun i x u => ?_⟩,d,t,?_,fun x u => ⟨fun g => ?_,fun g => ?_⟩⟩
  · apply (K.same ..).mp
    change K.T p i x = K.T q i x
    rw [f,move,if_neg u]
  · apply (K.same ..).mp
    exact (f h (K.ops.root p)).trans (by rw [move,if_pos rfl,if_pos rfl];exact (K.atNumber 0).symm)
  · exact (f h x).trans (by rw [move,if_pos rfl,if_neg u,if_pos g,K.plainLevel t];rfl)
  · apply (K.same ..).mp
    exact (f h x).trans (by rw [move,if_pos rfl,if_neg u,if_neg g];rfl)

def FiniteSheet (A : Sheet) := ∃ n, ∀ i x, n ≤ i ∨ n ≤ x → A i x = num 0

theorem finite (p) : FiniteSheet (K.T p) := by
  obtain ⟨n,t⟩ := K.ends (K.ops.data p)
  refine ⟨n,fun i x d => ?_⟩
  change K.letter (K.nth _ (K.join i x)) = _
  rw [t _ _ d,K.atBlank]

theorem encode (p r : Nat) (A : Sheet) (u : Marked.plain A) (t : FiniteSheet A) :
    ∃ q, K.ops.layout p = K.ops.layout q ∧ K.ops.root p = K.ops.root q ∧
      K.ops.floor q = r ∧ K.T q = A := by
  obtain ⟨n,d⟩ := t
  obtain ⟨v,g⟩ := K.write (fun i x => K.put (A i x)) n (fun i x e => by
    rw [d i x e];exact K.blank)
  refine ⟨K.ops.make (K.ops.layout p) r v (K.ops.root p),?_⟩
  simp only [Ops.make,Ops.layout,Ops.root,Ops.floor,ops,K.first,K.second]
  refine ⟨trivial,trivial,trivial,?_⟩
  funext i x
  simp only [T,Ops.cell,Ops.data,ops,K.first,K.second,g,K.letterPut (u i x)]

theorem bareExists (h p) : ∃ q, K.ops.bare h p q := by
  have a := K.origin p
  obtain ⟨n,d⟩ := K.finite p
  let A := unveil (K.T p) (spot (K.ops.root p) h)
  have t : FiniteSheet A := by
    refine ⟨n,fun i x e => ?_⟩
    simp [A,unveil,d i x e,expose]
  have b : Marked.plain A := by
    intro i x
    unfold A unveil
    split
    · rw [K.exposed]
      exact show Field.raw (K.letter (K.join 0 _)) from by rw [K.atNumber];trivial
    exact a _ _
  obtain ⟨q,l⟩ := K.encode p (K.ops.floor p) A b t
  exact ⟨q,(K.bareIff ..).mpr l⟩

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.liftIff
#print axioms Arithmetic.Tables.bareExists

end IHMS2.Internal.Chart
