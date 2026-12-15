import IHMS2Z2.BM4ChartObservationReps

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

open OrdinalChart (Code IsWellOrder InitialIso Below)
open OrdinalTypes (Label OrdType typeOf)
variable {hM : Theory.Models M Z2}

open OP Machine Inner Mirror
open Inner.Word Inner.Letter
namespace Arithmetic.Board
variable {X : Real M} {K : Tables} {w : Nat} (b : Board (model hM X) K w)
variable {i j k l n m x y z p q : Num M}
variable {f g : OrdType hM → Num M} {U V : OrdType hM → Obj hM X}
variable {P Q R A B : Obj hM X}

variable {h u : Nat} {D E Y Z : Obj hM X}


variable {d : 0 < w}

open Boundary
local notation "Ω" => lex (order hM X)

variable {a : Obj hM X}


theorem commonThreshold (F : Obj hM X) (u : ∀ i, (b.registry d).Level h (row F i)) :
    ∃ a, Rank a ∧ ∀ i, Before (Tape.bound (tape (row F i))) a := by
  obtain ⟨T,r⟩ := tabulate (f:=fun i => Tape.bound (tape (row F i)))
    (by unfold Tape.bound tape;repeat' pair_rule)
  have v (i) : Rank (row T i) := by
    rw [r];exact (u i).1.1.1.1
  obtain ⟨a,l,g⟩ := Rank.beyond T v
  exact ⟨a,l,fun i => by rw [←r];exact g i⟩

theorem covers (l : h+1 ≤ w) (C : Obj hM X → Prop)
    (g : ∀ P, C P → (b.registry d).Level h P) : (b.observe d h).Covers C := by
  intro F u
  have t i := g _ (u i)
  obtain ⟨a,r,s⟩ := b.commonThreshold F t
  let J := fun i => b.Reps d h a (row F i)
  have f : Invariant J := by
    intro _ _ _ _
    unfold J
    apply b.repsDef <;> code_solve
  refine ⟨J,f,fun _ => b.repsFinite _ _ _ _,fun i _ k => b.repStep (t i) k,?_⟩
  intro i j e z
  refine ⟨e,?_⟩
  intro A p
  obtain ⟨Q,m,k⟩ := b.extractRep l (t i) r (s i) p
  obtain ⟨R,n,v,c⟩ := z Q m
  have y := b.throughMono _ a (d:=d) (P:=Q) (Q:=R) v c k
  exact b.useRep (t j) n ((Ω).tr (b.capped (t i).1 p) e) y

end Arithmetic.Board
#print axioms Arithmetic.Board.commonThreshold
#print axioms Arithmetic.Board.covers

end IHMS2.Internal.Chart
