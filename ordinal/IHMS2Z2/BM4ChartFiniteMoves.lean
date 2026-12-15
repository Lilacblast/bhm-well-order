import IHMS2Z2.BM4ChartPhysicalLift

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

theorem liftExists (p h) (l : K.ops.plain p 0 (K.ops.root p))
    (a : K.ops.plain p h (K.ops.root p)) : ∃ q, K.ops.lift h p q := by
  have origin0 := (K.numberIff ..).mp l
  obtain ⟨n,d⟩ := K.finite p
  let r := K.ops.root p
  let A := move (K.T p) h r (K.ops.floor p)
  have u : Marked.plain A := by
    intro i x
    have v := K.origin p h x
    by_cases e : i = h
    · subst i
      unfold A move
      rw [if_pos rfl]
      split
      · trivial
      split
      · cases k : K.T p h x <;> rw [k] at v <;> try exact v
        simp only [Field.shift];split <;> trivial
      exact v
    rw [show A i x = K.T p i x from if_neg e]
    exact K.origin p i x
  have t : FiniteSheet A := by
    refine ⟨n+r+h+2,fun i x g => ?_⟩
    by_cases e : i = h
    · subst i
      have bound : n+r+1 < x := by omega
      have no : ¬ Marked.gate (keys (K.T p)) h r x := by
        intro on
        cases h with
        | zero =>
          have v : n+r+1 ∈ path (keys (K.T p)) 0 x := by rw [path];simp;omega
          have bad := on.2 _ v (by omega) bound
          have z : keys (K.T p) 0 (n+r+1) = 1 := by
            rw [keys,d _ _ (.inr (by omega))];rfl
          rw [z] at bad
          change 0 < keys (K.T p) 0 r at origin0
          omega
        | succ h =>
          have v : r ∈ path (keys (K.T p)) 1 x := priorRows on.1 (by omega)
          have bad := insideRank v (memLast _ 0 x) (by omega)
          have z : keys (K.T p) 0 x = 1 := by
            rw [keys,d _ _ (.inr (by omega))];rfl
          rw [z] at bad
          change 0 < keys (K.T p) 0 r at origin0
          omega
      unfold A move
      rw [if_pos rfl,if_neg (show ¬x = r by omega),if_neg no,d _ _ (.inr (by omega))]
    rw [show A i x = K.T p i x from if_neg e,d _ _ (by omega)]
  obtain ⟨q,m,z,b,f⟩ := K.encode p (K.ops.floor p+1) A u t
  exact ⟨q,(K.liftIff ..).mpr ⟨m,z,b,(K.numberIff ..).mp a,f⟩⟩

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.liftExists

end IHMS2.Internal.Chart
