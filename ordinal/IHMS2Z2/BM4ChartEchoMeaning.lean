import IHMS2Z2.BM4ChartEchoTest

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

variable {a : Nat}

theorem underIff (l : h ≤ w) (k : Nat) : K.ops.under w h k ↔ k % w < h := by
  change (∃ j i, j < h ∧ k = j + i*w) ↔ k % w < h
  constructor
  · rintro ⟨j,i,u,rfl⟩
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le u l)]
    exact u
  exact fun e => ⟨k%w,k/w,e,by rw [Nat.mul_comm, Nat.mod_add_div]⟩

theorem crossesIff (l : h ≤ w) (a k : Nat) (u : Letter) :
    K.ops.crosses w h a k (K.symbol u) ↔ hit (schedule w h a k) u = true := by
  rw [Ops.crosses,K.underIff l]
  cases u <;> simp only [symbol,Ops.sym,Ops.category,Ops.index,ops,K.first,K.second,id,schedule] <;>
    split <;> simp [hit] <;> omega

theorem rawIff (u : Letter) :
    (¬ K.ops.category (K.symbol u) = K.ops.lit 1) ↔ IHMS2.Field.raw u := by
  cases u <;> simp [IHMS2.Field.raw,symbol,Ops.sym,Ops.category,ops,K.first]

theorem echoIff (l : h ≤ w) (a k : Nat) (u v : Letter) :
    K.ops.echoAt w h a k (K.symbol u) (K.symbol v) ↔ Echo (schedule w h a k) u v := by
  have g := not_congr (K.rawIff u)
  rw [Classical.not_not] at g
  rw [Ops.echoAt,K.rawIff,g,K.crossesIff l,K.symbolEq,Echo,Bool.not_eq_true]

theorem echoed (t : K.Track w h p q a) (m : K.ops.active p h x) :
    K.ops.echoes w h (K.stream w h) (K.ops.point p x) (K.ops.point q x) a := by
  intro i l c
  apply (K.echoIff t.high ..).mpr
  exact K.trackRead t m l (fun j u => (K.rawIff _).mp (c j u))

theorem trackSign (t : K.Track w h p q a) (m : K.ops.active p h x)
    (v : K.ops.active (K.ops.point p x) h y) :
    Lex (K.text w h (K.ops.point p y)) (K.text w h (K.ops.point p x)) ↔
    Lex (K.text w h (K.ops.point q y)) (K.text w h (K.ops.point q x)) := by
  rw [K.supportIff w,K.pointE,K.pointT,K.pointR] at v
  rw [K.pointText,K.pointText,K.pointText,K.pointText,t.layout]
  exact ((relLevel (K.chart t).2.2.2 t.high ((K.supportIff w ..).mp m)).sign y v).2

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.underIff
#print axioms Arithmetic.Tables.crossesIff
#print axioms Arithmetic.Tables.echoed
#print axioms Arithmetic.Tables.trackSign

end IHMS2.Internal.Chart
