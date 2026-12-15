import IHMS2Z2.BM4ChartRestriction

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

theorem Well.robust {E : Obj hM X → Obj hM X → Prop} {A : Obj hM X → Prop}
    (w : Well E A) {p : Num M → Obj hM X} (d : SetExpr X (fun v => p (number v)))
    (m : ∀ i, A (p i)) : Seq.Robust hM X (fun i j => E (p i) (p j)) := by
  obtain ⟨F,e⟩ := tabulate (f := p) d
  intro B _ bad
  obtain ⟨G,g⟩ := subseq F B
  apply w G (fun i => by rw [g,e];exact m _)
  intro i j l
  rw [g,g,e,e]
  exact bad i j l

namespace View

variable {O : View hM X} {A : Obj hM X → Prop}
variable {F G : Obj hM X}

namespace Facts
variable (h : O.Facts A)

include h in
theorem boundedCoord
    (a : ∀ i, ∃ x, A x ∧ below (O.mass x) (succ n) ∧ O.points x (row G i)) :
    ¬Seq.Thin O.Coord G := by
  have q : Seq.Test hM X (fun i j => O.le (left (row G i)) (left (row G j))) := by
    intro _ _ _ _
    apply O.leDef <;> repeat' pair_rule
  have l := (h.bounded n).robust (p := fun i => left (row G i))
    (by repeat' pair_rule) (by
      intro i
      obtain ⟨x,t,s,p⟩ := a i
      exact ⟨x,t,s,.inr ⟨_,p,.inl rfl⟩⟩)
  have r := (h.bounded n).robust (p := fun i => right (row G i))
    (by repeat' pair_rule) (by
      intro i
      obtain ⟨x,t,s,p⟩ := a i
      exact ⟨x,t,s,.inr ⟨_,p,.inr rfl⟩⟩)
  obtain ⟨i,j,b,v,w⟩ := Seq.product q l r
  exact fun s => s i j b ⟨v,w⟩

include h in
theorem boundedE (a : Local A F) (l : ∀ i, below (O.mass (row F i)) (succ n)) :
    ¬Seq.Thin O.E F := by
  have q : Seq.Test hM X (fun i j => O.V (row F i) (row F j)) := by
    intro _ _ _ _
    apply O.vDef <;> code_solve
  have v := (h.bounded n).robust (p := fun i => O.value (row F i))
    (by apply O.valDef;code_solve) (fun i => ⟨_,a i,l i,.inl rfl⟩)
  have d : Invariant (fun i => O.points (row F i)) := by
    intro _ _ _ _
    apply O.ptsDef <;> code_solve
  have r := Seq.robustDom O.coordDef d (fun i => h.finite _ (a i)) (by
    intro G e
    apply h.boundedCoord (n := n)
    intro i
    obtain ⟨j,t⟩ := e i
    exact ⟨_,a j,l j,t⟩)
  obtain ⟨i,j,b,x,y⟩ := Seq.product q v r
  exact fun t => t i j b ⟨x,y⟩

theorem small : h.problem.Small := by
  intro x F r s
  apply h.boundedE (n := O.mass x) (h.inside s) _ (h.thin s)
  intro i
  rcases r i with u|u
  · rw [u]
    exact self_succ hM _
  exact (below_succ hM _ _).mpr (.inl (u.drops h.problem.massDef h.problem.decr))

end Facts
end View
end Inner
#print axioms Inner.View.Facts.small

end IHMS2.Internal.Chart
