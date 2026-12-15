import IHMS2Z2.BM4ChartSymbolSemantics
import IHMS2Z2.BM4ChartReadingSite
import IHMS2.RibbonOrder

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

noncomputable def letters (w h p : Nat) :=
  strand (code (K.T p) h (K.ops.root p)) w

noncomputable def stream (w h p i : Nat) := K.symbol (K.letters w h p i)

theorem gateAtIff (p i) (l : j < h) :
    K.ops.gateAt h p j i ↔ gate (keys (K.T p)) j (K.ops.root p) (K.ops.root p + i) := by
  change (∃ a, a ≤ h ∧ j = a ∧ K.ops.gate p a _ _) ↔ _
  constructor
  · rintro ⟨a,_,rfl,t⟩
    exact (K.gateIff ..).mp t
  exact fun a => ⟨j,Nat.le_of_lt l,rfl,(K.gateIff ..).mpr a⟩

theorem coneAtIff (h p j i y) :
    K.ops.coneAt h p j i y ↔ y = K.symbol (code (K.T p) h (K.ops.root p) j i) := by
  unfold Ops.coneAt
  dsimp only
  have a : K.ops.lt j (K.ops.lit h) ↔ j < h := Iff.rfl
  have u : K.ops.lit 0 = 0 := rfl
  rw [a,code]
  by_cases l : j < h
  · rw [if_pos l,K.gateAtIff p i l]
    by_cases r : i = 0
    · simp [u,l,r,symbol]
    rw [if_neg r]
    split <;> rename_i g <;> simp only [l,r,g,u,K.drawIff,K.relIff] <;> simp <;> rfl
  simp only [l,if_false,K.drawIff]
  simp
  rfl

theorem streamAt (h p i) (l : j < w) :
    K.stream w h p (K.ops.addr w j i) = K.symbol (code (K.T p) h (K.ops.root p) j i) :=
  congrArg K.symbol (printed (t:=i) _ l)

theorem readAtIff (l : 0 < w) (h p k y) :
    K.ops.readAt w h p k y ↔ K.stream w h p k = y := by
  constructor
  · rintro ⟨j,i,a,rfl,d⟩
    exact (K.streamAt h p i (j:=j) (w:=w) a).trans ((K.coneAtIff ..).mp d).symm
  rintro rfl
  have r : k = K.ops.addr w (k%w) (k/w) := by
    change k = k%w + k/w*w
    rw [Nat.mul_comm (k/w),Nat.mod_add_div]
  refine ⟨_,_,Nat.mod_lt _ l,r,(K.coneAtIff ..).mpr ?_⟩
  rfl

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.coneAtIff
#print axioms Arithmetic.Tables.readAtIff

end IHMS2.Internal.Chart
