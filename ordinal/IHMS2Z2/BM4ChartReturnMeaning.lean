import IHMS2Z2.BM4ChartReturnTests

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

theorem risesIff (p h x y : Nat) :
    K.ops.rises p h x y ↔ keys (K.T p) h x < keys (K.T p) h y := K.smallerIff ..

theorem revisitIff (w h p x : Nat) :
    K.ops.revisit h p x ↔ K.ops.root p < x ∧
      support (K.E w p) (K.T p) h (K.ops.root p) x ∧ Return (K.T p) h (K.ops.root p) x := by
  rw [Ops.revisit,K.supportIff w,K.risesIff]
  constructor
  · rintro ⟨l,a,e,g⟩
    have m (z) (v : z ∈ path (keys (K.T p)) h x) (r : K.ops.root p ≤ z) :
        keys (K.T p) h (K.ops.root p) ≤ keys (K.T p) h z :=
      Nat.le_of_not_gt (fun u => g z ((K.pathIff ..).mpr v) (Nat.not_lt_of_le r)
        ((K.risesIff ..).mpr u))
    exact ⟨l,a,⟨⟨a.2.1,Nat.le_antisymm (m x (memLast ..) (Nat.le_of_lt l))
      (Nat.le_of_not_gt e),m⟩⟩⟩
  rintro ⟨l,a,⟨⟨_,e,g⟩⟩⟩
  refine ⟨l,a,Nat.not_lt_of_ge (Nat.le_of_eq e.symm),?_⟩
  intro z v r u
  exact Nat.not_lt_of_le (g z ((K.pathIff ..).mp v) (Nat.le_of_not_gt r))
    ((K.risesIff ..).mp u)

theorem firstIff (w h p x : Nat) :
    K.ops.firstReturn h p x ↔
      support (K.E w p) (K.T p) h (K.ops.root p) x ∧ NextAt (K.T p) h (K.ops.root p) x := by
  rw [Ops.firstReturn,K.revisitIff w]
  constructor
  · rintro ⟨⟨l,a,g⟩,f⟩
    refine ⟨a,g,l,?_⟩
    rintro z ⟨u,e⟩ r s k
    have t : support (K.E w p) (K.T p) h (K.ops.root p) z :=
      ⟨a.1,comparable a.2.1 u e,Nat.lt_of_le_of_lt (pathLimit u) a.2.2⟩
    exact f z ⟨(K.revisitIff w ..).mpr ⟨r,t,k⟩,s,(K.pathIff ..).mpr u⟩
  rintro ⟨a,g,l,f⟩
  refine ⟨⟨l,a,g⟩,?_⟩
  rintro z ⟨v,s,u⟩
  obtain ⟨r,_,k⟩ := (K.revisitIff w ..).mp v
  exact f z ⟨(K.pathIff ..).mp u,Nat.le_of_lt r⟩ r s k

theorem finalEntry (g : K.Geo w w p) (v : K.ops.kid w p x) :
    K.ops.firstReturn w p x := by
  obtain ⟨a,e⟩ := (K.kidIff w ..).mp v
  have z (j) (l : w ≤ j) (y) : K.T p j y = num 0 := g.1.pad y j l
  have c (y) : keys (K.T p) w y = 1 := by rw [keys,z w (Nat.le_refl _)];rfl
  apply (K.firstIff w ..).mpr
  refine ⟨a,⟨⟨a.2.1,by rw [c,c],fun y _ _ => by rw [c,c]; exact Nat.le_refl _⟩⟩,e.2.1,?_⟩
  intro y k l s _
  exact Nat.ne_of_gt l (e.2.2 y k s)

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.revisitIff
#print axioms Arithmetic.Tables.firstIff
#print axioms Arithmetic.Tables.finalEntry

end IHMS2.Internal.Chart
