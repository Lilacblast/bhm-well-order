import IHMS2Z2.BM4ChartFamilyEmbedding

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

def kid (h : Nat) (p x : D) :=
  O.active p h x ∧ O.lt (O.root p) x ∧
    ∀ y, O.On p h y x → O.lt (O.root p) y → O.lt y x → False

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem Bridge.kid (e : Bridge L J) (h) : Rel2 (L.kid h) (J.kid h) := by
  intro _ _ _ _ _ v t
  have p := v.value
  have q := t.value
  apply Law.and ((e.active h).app p q)
  apply Law.and (e.lt.app (e.two.app p) q)
  apply Law.all
  apply Law.imp (e.on h p.up Value.top q.up)
  apply Law.imp (e.lt.app (e.two.app p.up) Value.top)
  exact (e.lt.app Value.top q.up).neg

open IHMS2.Copies IHMS2.Marked IHMS2.Spine IHMS2.Link

namespace Tables
variable (K : Tables) {w h p x : Nat}
theorem kidIff (w h p x : Nat) :
    K.ops.kid h p x ↔ support (K.E w p) (K.T p) h (K.ops.root p) x ∧
      Edge (keys (K.T p)) h (K.ops.root p) x := by
  rw [Ops.kid,K.supportIff w]
  constructor
  · rintro ⟨a,l,v⟩
    refine ⟨a,a.2.1,l,?_⟩
    rintro y ⟨m,e⟩ r
    exact (Nat.eq_or_lt_of_le e).elim Eq.symm
      (fun j => False.elim (v _ ((K.pathIff ..).mpr m) j r))
  rintro ⟨a,e⟩
  exact ⟨a,e.2.1,fun y m u l =>
    Nat.ne_of_lt u (e.2.2 y ⟨(K.pathIff ..).mp m,Nat.le_of_lt u⟩ l).symm⟩

theorem kidExit (g : K.ops.kid h p x) : K.ops.exit p h x :=
  ⟨g.2.1,g.1.2.2,g.1.2.1,fun y v l u => (g.2.2 y v l u).elim⟩
end Tables

end Arithmetic
#print axioms Arithmetic.Bridge.kid
#print axioms Arithmetic.Tables.kidIff
#print axioms Arithmetic.Tables.kidExit

end IHMS2.Internal.Chart
