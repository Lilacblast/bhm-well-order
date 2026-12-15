import IHMS2Z2.BM4InternalArithmetic

namespace IHMS2.Internal

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real column member columnAt zero succ)
variable {M : Structure.{0,0,0,0} sig}

open History (numB numF)
open DiagramFormula (numberQuantifiers)
open Item1IntrinsicSevenChallenger (sentence)

variable {p q : Binary}

structure WeakOrder (M : Structure.{0,0,0,0} sig) (p : Binary) : Prop where
  trans : ∀ x y z : Num M, Rel p x y → Rel p y z → Rel p x z
  split : ∀ x y z : Num M, Rel p x y → Rel p x z ∨ Rel p z y

private def weakLaw (p : Binary) : Sentence sig :=
  .forallE N <| .forallE N <| .forallE N <|
    let x : NT [N,N,N] [] := numB (.there (.there .here))
    let y := numB (B := [N,N,N]) (F := []) (.there .here)
    let z := numB (B := [N,N,N]) (F := []) .here
    .imp (at₂ p x y) <| .conj (.imp (at₂ p y z) (at₂ p x z))
      (.disj (at₂ p x z) (at₂ p z y))

private theorem weak_read : (weakLaw p).TrueIn M ↔ WeakOrder M p := by
  simp only [weakLaw,Formula.TrueIn,Formula.satisfies,at₂_read]
  exact ⟨fun h => ⟨fun x y z k => (h x y z k).1,fun x y z k => (h x y z k).2⟩,
    fun h x y z k => ⟨h.trans x y z k,h.split x y z k⟩⟩

theorem WeakOrder.transfer (s : WeakOrder fullModel p) (hp : numberQuantifiers p = true)
    (a : Accurate M) : WeakOrder M p := by
  have u {B F} (x y : NT B F) :
      numberQuantifiers (at₂ p x y) = true := (nq_subst _ _).trans hp
  exact weak_read.mp (a _ ⟨by simp only [weakLaw,numberQuantifiers,N,u,Bool.true_and],
    weak_read.mpr s⟩)

end IHMS2.Internal
