import IHMS2Z2.BM4ChartPhysicalSites
import IHMS2Z2.BM4ChartSymbols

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

def symbol : Letter → Nat
  | .num n => K.ops.sym 2 0 n
  | .star n => K.ops.sym 1 0 n
  | .tag r n => K.ops.sym 0 r n

theorem eqJoin (a b c d) : K.join a b = K.join c d ↔ a = c ∧ b = d := by
  constructor
  · intro e
    exact ⟨(K.first ..).symm.trans ((congrArg K.one e).trans (K.first ..)),
      (K.second ..).symm.trans ((congrArg K.two e).trans (K.second ..))⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem symbolEq (a b) : K.symbol a = K.symbol b ↔ a = b := by
  cases a <;> cases b <;> simp [symbol,Ops.sym,ops,K.eqJoin]

theorem symbolLt (a b) : K.ops.prior (K.symbol a) (K.symbol b) ↔ lt a b := by
  cases a <;> cases b <;>
    simp [Ops.prior,Ops.category,Ops.index,Ops.payload,symbol,Ops.sym,ops,K.first,K.second,lt]

theorem drawIff (u y) : K.ops.draw u y ↔ y = K.symbol (K.letter u) := by
  simp only [letter,Ops.draw,ops,id]
  cases K.one u <;> simp [symbol,ops,Ops.sym]

theorem recolorIff (b u y) : K.ops.recolor b u y ↔ y = K.symbol (relative b (K.letter u)) := by
  rw [Ops.recolor,K.drawIff]
  change ((¬ K.one u = 0) ∧ _) ∨
    (K.one u = 0 ∧
      ((¬ b < K.two u) ∧ y = K.ops.sym 1 0 (K.two u) ∨
        b < K.two u ∧ ∃ n, b + n = K.two u ∧ y = K.ops.sym 2 0 n)) ↔ _
  unfold letter
  cases K.one u with
  | succ r => simp [relative]
  | zero =>
    by_cases h : K.two u ≤ b
    · simp [relative,symbol,h,Nat.not_lt.mpr h]
    simp [relative,symbol,h,Nat.lt_of_not_le h]
    constructor
    · rintro ⟨n,d,rfl⟩
      rw [←d,Nat.add_sub_cancel_left]
    intro r
    exact ⟨K.two u - b,by omega,r⟩

theorem relIff (v u y) :
    K.ops.rel v u y ↔ y = K.symbol (relative (level (K.letter v)) (K.letter u)) := by
  simp only [Ops.rel,K.recolorIff]
  change ((K.one v = 0) ∧ y = K.symbol (relative (K.two v) (K.letter u))) ∨
    (¬ K.one v = 0) ∧ y = K.symbol (relative 0 (K.letter u)) ↔ _
  conv => rhs; rw [letter]
  cases K.one v <;> simp [level]

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.symbolLt
#print axioms Arithmetic.Tables.symbolEq
#print axioms Arithmetic.Tables.relIff

end IHMS2.Internal.Chart
