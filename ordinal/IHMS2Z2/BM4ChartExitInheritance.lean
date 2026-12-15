import IHMS2Z2.BM4ChartAvailableMoves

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

theorem exitBare (l : i < h) (a : K.ops.bare h p q) (t : K.ops.exit q i x) :
    K.ops.exit p i x := by
  obtain ⟨u,r,_,v⟩ := (K.bareIff ..).mp a
  refine ⟨by rw [r];exact t.1,by rw [Ops.width,u];exact t.2.1,?_⟩
  have k := (K.gateIff ..).mp t.2.2
  rw [←r,v] at k
  change gate (keys (uncover (K.T p) h (K.ops.root p))) i (K.ops.root p) x at k
  apply (K.gateIff ..).mpr
  simpa only [gate,uncoverKey l,uncoverPath (Nat.le_of_lt l)] using k

theorem exitLift (l : i ≤ h) (a : K.ops.lift h p q) (t : K.ops.exit q i x) :
    K.ops.exit p i x := by
  obtain ⟨u,r,_,pos,v⟩ := (K.liftIff ..).mp a
  refine ⟨by rw [r];exact t.1,by rw [Ops.width,u];exact t.2.1,?_⟩
  have k := (K.gateIff ..).mp t.2.2
  rw [←r,v] at k
  apply (K.gateIff ..).mpr
  rcases Nat.lt_or_eq_of_le l with l|rfl
  · exact (gateBelow l).mp k
  exact (gateAtRoot pos).mp k

theorem flagged (l : K.ops.lift h p q) (e : K.ops.exit p h x)
    (u : K.ops.flag q h x = i+1) :
    K.ops.flag p h x = i+1 ∨
      (K.ops.plain p h x ∧ ¬ K.ops.rises p h (K.ops.root p) x ∧ K.ops.floor p = i) := by
  have v := (l.2.2.2.2 x (Nat.ne_of_gt e.1)).1 e.2.2
  have n : K.ops.lit h = h := rfl
  rw [n] at v
  unfold Ops.flag at u
  rcases v with ⟨_,t⟩|⟨t,y|y⟩
  · rw [t] at u
    exact .inl u
  · rw [y.2] at u
    have f := l.2.2.1
    rw [n] at f
    refine .inr ⟨t,?_,Nat.succ.inj ((K.first ..).symm.trans u)⟩
    exact fun r => r.2.elim (fun g => g f) y.1
  exact (Nat.noConfusion (show (0:Nat) = i+1 from y.2.1.symm.trans u))

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.exitBare
#print axioms Arithmetic.Tables.exitLift
#print axioms Arithmetic.Tables.flagged

end IHMS2.Internal.Chart
