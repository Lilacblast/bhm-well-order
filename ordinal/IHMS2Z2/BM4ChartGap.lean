import IHMS2Z2.BM4ChartPromotion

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

variable {a b c d e f x y z u v w : OrdType hM}

open OP Machine
variable {X : Real M}

namespace Inner

variable {i j k : OrdType hM → OrdType hM} {f g : OrdType hM → Num M}
variable {p r : OrdType hM → Prop}

variable {U V W : OrdType hM → SetOf hM X}

variable {R S T : SetOf hM X}

variable {L : Num M → SetOf hM X → SetOf hM X → Prop}
variable {i' j' n m : Num M}
open DiagramColumns (below_succ below_zero)

namespace Gap
variable (D : Gap hM X)
variable {A B C F Y Z : Obj hM X}
variable {O P Q : Pool hM X}

theorem successor (o : D.Origins O) (step : D.StepBad) (select : D.Select)
    (R : Obj hM X) (r : D.Good O R) :
    ∃ Y, D.Good O Y ∧ D.limits.Improves R Y := by
  have sub : ∀ i x, D.Next R i x → O i x := fun i x a => r.closed o i x a.1
  obtain ⟨S,n,p⟩ := o.solve (D.nextDef R) sub step select (r.next o)
  obtain ⟨Y,v,w⟩ := splitAt n R S
  have a := p.across v w
  refine ⟨Y,⟨?_,?_,?_,?_,?_⟩,a,n,p.pivot v w⟩
  · intro i g
    by_cases l : below i n
    · rw [v _ l] at g ⊢
      exact r.src i g
    rw [w _ l] at g ⊢
    exact sub _ _ (p.src i g).1
  · intro i j l x y
    by_cases b : below i n
    · rw [v _ b] at x ⊢
      by_cases c : below j n
      · rw [v _ c] at y ⊢
        exact r.bad i j l x y
      rw [w _ c] at y ⊢
      exact r.safe i j _ l x (p.src j y).1.1
    have c : ¬below j n := fun e => b (below_trans hM l e)
    rw [w _ b] at x ⊢
    rw [w _ c] at y ⊢
    exact p.bad i j l x y
  · intro i j z l x g
    by_cases b : below i n
    · rw [v _ b] at x ⊢
      exact r.safe i j z l x (D.pull a j z g)
    have c : ¬below j n := fun e => b (below_trans hM l e)
    rw [w _ b] at x ⊢
    unfold Offers at g
    rw [w _ c] at g
    exact p.safe i j z l x g
  · intro i z t
    by_cases b : below i n
    · rw [v _ b]
      exact r.bound i z (D.eligMono (D.pull a) t)
    rw [w _ b]
    exact p.bound i z (r.promote o a w b t)
  · apply D.bigMono (P := D.Offers S) _ p.live
    intro i x h
    have l : ¬below i n := fun b => D.present h (p.first.2 i b)
    unfold Offers
    rw [w i l]
    exact h

/-- The selective gap argument over the possibly nonstandard numbers of M. -/
theorem noBadOrigins (o : D.Origins O) (step : D.StepBad) (select : D.Select) :
    ¬D.Big O :=
  fun b => D.limits.noRows (good := D.Good O) (D.goodDef o.defn)
    (D.initial o step select b) (D.successor o step select) (D.goodLimit O step)

end Gap
end Inner

#print axioms Inner.Gap.successor
#print axioms Inner.Gap.noBadOrigins

end IHMS2.Internal.Chart
