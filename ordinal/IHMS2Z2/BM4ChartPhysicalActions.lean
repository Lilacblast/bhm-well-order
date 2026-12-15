import IHMS2Z2.BM4ChartPhysicalSites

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

def put : Letter → Nat
  | .num v => K.join 0 v
  | .tag a v => K.join (a+1) v
  | .star v => K.join 0 v

theorem putLetter (u) : K.put (K.letter u) = u := by
  unfold letter
  split <;> simp only [put,Nat.add_one] <;> rename_i e <;> rw [←e,K.split]

theorem letterPut {u} (a : Field.raw u) : K.letter (K.put u) = u := by
  cases u <;> simp_all [put,Field.raw]

theorem same (u v) : K.letter u = K.letter v ↔ u = v :=
  ⟨fun e => (K.putLetter u).symm.trans ((congrArg K.put e).trans (K.putLetter v)),congrArg _⟩

theorem shiftIff (s b u v) : K.ops.shift s b u v ↔
    K.letter v = Field.shift s b (K.letter u) := by
  simp only [Ops.shift,ops,id]
  obtain ⟨i,n,rfl⟩ : ∃ i n, u = K.join i n := ⟨_,_,(K.split u).symm⟩
  obtain ⟨j,m,rfl⟩ : ∃ j m, v = K.join j m := ⟨_,_,(K.split v).symm⟩
  have eq (a b c d) : K.join a b = K.join c d ↔ a = c ∧ b = d := by
    constructor
    · intro e
      have f := congrArg K.one e
      have g := congrArg K.two e
      rw [K.first,K.first] at f
      rw [K.second,K.second] at g
      exact ⟨f,g⟩
    · rintro ⟨rfl,rfl⟩;rfl
  cases i <;> cases j <;> simp [K.first,K.second,eq,Field.shift] <;>
    split <;> simp_all <;> omega

theorem exposed (p i x) :
    expose (K.T p i x) = K.letter (K.ops.join (K.ops.lit 0) (K.ops.load p i x)) := by
  unfold T Ops.load
  change expose (K.letter _) = K.letter (K.join 0 (K.two _))
  rw [K.atNumber,letter]
  split <;> rfl

theorem plainLevel (a : K.ops.plain p h x) :
    level (K.T p h x) = K.ops.load p h x := by
  change K.one _ = 0 at a
  rw [T,letter,a]
  rfl

theorem bareIff (h p q) : K.ops.bare h p q ↔
    K.ops.layout p = K.ops.layout q ∧ K.ops.root p = K.ops.root q ∧
    K.ops.floor q = K.ops.floor p ∧ K.T q = unveil (K.T p) (spot (K.ops.root p) h) := by
  unfold Ops.bare Ops.sameOff
  simp only [show K.ops.lit h = h from rfl]
  constructor
  · rintro ⟨⟨a,b,c⟩,d,e,f⟩
    refine ⟨a,b,d,?_⟩
    funext i x
    by_cases l : i = h
    · subst i
      by_cases u : x = K.ops.root p
      · subst x
        rw [unveil,if_pos ⟨rfl,rfl⟩,K.exposed,T,e]
      rw [unveil,if_neg (fun w => u w.1.symm),T,T,f _ u]
    rw [unveil,if_neg (fun w => l w.2.symm),T,T,c _ _ l]
  rintro ⟨a,b,d,e⟩
  have f (i x) : K.T q i x = unveil (K.T p) (spot (K.ops.root p) h) i x := by rw [e]
  refine ⟨⟨a,b,fun i x l => ?_⟩,d,?_,fun x u => ?_⟩
  · apply (K.same ..).mp
    change K.T p i x = K.T q i x
    rw [f,unveil,if_neg (fun w => l w.2.symm)]
  · apply (K.same ..).mp
    exact (f h (K.ops.root p)).trans (by rw [unveil,if_pos ⟨rfl,rfl⟩,K.exposed])
  · apply (K.same ..).mp
    exact (f h x).trans (by rw [unveil,if_neg (fun w => u w.1.symm)];rfl)

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.bareIff
#print axioms Arithmetic.Tables.shiftIff

end IHMS2.Internal.Chart
