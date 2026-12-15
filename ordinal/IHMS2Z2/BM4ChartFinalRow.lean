import IHMS2Z2.BM4ChartPhysicalReturns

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

variable {A B C D F G Y Z : Obj hM X}
variable {E H : Obj hM X → Obj hM X → Prop}

namespace Layer
variable (D : Layer hM X)

structure FinalRow : Prop where
  facts : ∀ k, D.obs.Facts (D.colors.Slice D.actual k)
  direct : ∀ {x y}, D.actual x → D.child x y → D.obs.step x y

theorem finalSound (v : D.FinalRow) (r : D.Recover) : D.Sound := by
  apply D.colors.merge D.drops
  intro k
  apply (v.facts k).localRecovery
  intro F m w
  apply r F (fun i => D.inside (m i).1)
  apply w.mono
  rintro _ ⟨i,u⟩
  exact ⟨i,v.direct (m i).1 u⟩

/-- Unused level above the last physical row. -/
def ceiling : Layer hM X := { D with
  domain := fun _ => False
  actual := fun _ => False
  inside := id
  actDef := by intro _ _; exact Form.false X
  drops := fun _ _ e => e.elim }

theorem ceilingTop : D.ceiling.Top :=
  ⟨fun e => False.elim e,fun e => False.elim e,fun e => False.elim e⟩

theorem ceilingUp : D.Up D.ceiling :=
  ⟨fun _ e => False.elim e,fun _ _ _ _ l => l,fun _ m => False.elim (m (zero M))⟩

theorem ceilingDown (v : D.FinalRow) : D.Down D.ceiling := by
  refine ⟨v.facts,?_⟩
  intro k F m
  refine ⟨fun _ => False,?_,?_⟩
  · refine ⟨?_,fun _ _ e => False.elim e,?_,fun _ _ _ h => False.elim h.1,
      fun _ _ g => False.elim (g (zero M)).1⟩
    · intro _ _
      exact Form.false X
    intro i
    refine ⟨?_,fun h => False.elim h.1,fun h => False.elim h.1,fun h => False.elim h.1,
      fun h => False.elim h.1,fun _ h => False.elim h.1,?_,fun h => False.elim h.1,
      fun h => False.elim h.1,fun _ g => False.elim (g (zero M)).1⟩
    · intro _ _
      apply D.colors.sliceDef (A:=fun _ => False) (by intro _ _; exact Form.false X) <;> code_solve
    intro _ _ a
    obtain ⟨_,s,_⟩ := a (zero M)
    exact s.1.elim
  rintro _ ⟨i,e⟩
  exact .inr (.inl ⟨i,v.direct (m i).1 e⟩)

end Layer
end Inner

#print axioms Inner.Layer.finalSound
#print axioms Inner.Layer.ceilingUp
#print axioms Inner.Layer.ceilingDown

end IHMS2.Internal.Chart
