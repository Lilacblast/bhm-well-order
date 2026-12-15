import BHM.SourceForest
import IHMS2Z2.BM4ChartSeedGeometry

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

theorem write1 (f : Nat → Nat) (n) :
    ∃ c, ∀ i, i < n → K.nth c i = f i := by
  have : ∃ m, ∀ i, i < n → K.one i < m ∧ K.two i < m := by
    induction n with
    | zero => exact ⟨0,by omega⟩
    | succ n ih =>
      obtain ⟨m,u⟩ := ih
      refine ⟨m+K.one n+K.two n+1,fun i l => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with k|rfl
      · have h := u i k;omega
      omega
  obtain ⟨m,u⟩ := this
  obtain ⟨c,v⟩ := K.write
    (fun x y => if x < m ∧ y < m then f (K.join x y) else 0) m (fun x y l => if_neg (by omega))
  refine ⟨c,fun i l => ?_⟩
  have h := v (K.one i) (K.two i)
  rw [if_pos (u i l),K.split] at h
  exact h

theorem seedExists {s f : Nat → Nat} {d : Nat → Nat → Nat} {A : Rows}
    (b : ∀ j x, d i (K.join j x) = A j x) (pos : 0 < s i)
    (v : BSource A (s i) f) (pad : FiniteSheet (Marked.encode A)) :
    ∃ p, K.ops.startSheet s d i p := by
  obtain ⟨c,m⟩ := K.write1 f (s i)
  let l := K.ops.make (K.join (s i) c) 0 0 0
  obtain ⟨p,e,r,t,h⟩ := K.encode l 0 (Marked.encode A) (fun _ _ => trivial) pad
  have a : K.ops.layout p = K.join (s i) c := by
    rw [←e];simp [l,Ops.make,Ops.layout,ops,K.first]
  have n : K.ops.width p = s i := by
    rw [Ops.width,a];exact K.first _ _
  have k : K.ops.root p = 0 := by
    rw [←r];simp [l,Ops.make,Ops.root,ops,K.second]
  have g (x) (u : x < s i) : K.ops.span p x = f x := by
    rw [Ops.span,a]
    change K.nth (K.two _) x = f x
    rw [K.second,m _ u]
  refine ⟨p,(K.seedIff b).mpr ⟨n.symm ▸ pos,k,t,n,?_,h⟩⟩
  rw [n]
  refine ⟨fun x u => ?_,fun x u => ?_,fun x u => ?_⟩
  · rw [g x u];exact v.sizes.bound x u
  · rw [g x u];exact v.sizes.inside x u
  rw [g x u];exact v.sizes.outside x u

theorem matchRoot {s f : Nat → Nat} {d : Nat → Nat → Nat} {A : Rows}
    (b : ∀ j x, d i (K.join j x) = A j x)
    (v : BSource A (s i) f) (single : ∀ x, 0 < x → x < s i → 0 < A 0 x)
    (e : K.ops.startSheet s d i p) (l : K.ops.lift 0 p q) :
    K.ops.root q = 0 ∧ K.ops.span q 0 = s i ∧
      ∀ j x, x < s i → K.T q j x = num (A j x) := by
  obtain ⟨g,r,_,m,len,c⟩ := (K.seedIff b).mp e
  obtain ⟨a,u,_,_,t⟩ := (K.liftIff ..).mp l
  have z := (IHMS2.Real.initialZero (E:=⟨1,s i,f⟩) v (m ▸ g)).2
  rw [m] at len
  have positive : 0 < s i := m ▸ g
  refine ⟨u.symm.trans r,?_,?_⟩
  · rw [Ops.span,←a,←Ops.span]
    have bound := len.bound 0 positive
    by_cases smaller : K.ops.span p 0 < s i
    · have low := len.outside 0 positive (by omega)
      rw [Nat.zero_add,z] at low
      exact False.elim (Nat.not_lt_of_ge low (single _ bound.1 smaller))
    omega
  intro j x hx
  rw [t,r,c,move]
  by_cases d : j = 0
  · subst j
    rw [if_pos rfl]
    by_cases k : x = 0
    · subst x;rw [if_pos rfl,z]
    rw [if_neg k]
    have s := single x (by omega) hx
    split
    · simp [Marked.encode,z,level,Field.shift,Nat.not_le.mpr s]
    rfl
  rw [if_neg d];rfl

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.seedExists
#print axioms Arithmetic.Tables.matchRoot

end IHMS2.Internal.Chart
