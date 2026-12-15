import IHMS2Z2.BM4ChartSpread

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

def Smallest (P : Pool hM X) (x : Obj hM X) :=
  (∃ i, D.Elig P i x) ∧
  ∀ j y, D.Elig P j y → ¬D.V x y → ¬below (D.mass y) (D.mass x)

theorem smallestDef (d : Invariant P) : Query (D.Smallest P) := by
  intro U a
  unfold Smallest
  repeat' first | apply D.eligDef d | apply D.vDef | apply D.massDef | code_rule

theorem pickMass (d : Invariant P) {cut : Obj hM X → Prop} (c : Query cut)
    (down : ∀ x y, cut x → D.V y x → cut y)
    (e : ∃ i x, D.Elig P i x ∧ cut x) : ∃ x, D.Smallest P x ∧ cut x := by
  let p := fun n => ∃ i x, D.Elig P i x ∧ cut x ∧ D.mass x = n
  have a : Closed hM X p := by
    unfold Closed p
    repeat' first | apply D.eligDef d | apply c | apply D.massDef | code_rule
  obtain ⟨i,x,u,w⟩ := e
  obtain ⟨n,⟨j,y,r,s,h⟩,m⟩ := a.ambient.min hM ⟨_,i,x,u,w,rfl⟩
  refine ⟨y,⟨⟨j,r⟩,?_⟩,s⟩
  intro k z b t l
  rw [h] at l
  exact m _ l ⟨k,z,b,down _ _ s ((D.cmp _ _).resolve_left t),rfl⟩

variable {D}

theorem Origins.descending (o : D.Origins O) (d : Invariant P)
    (sub : ∀ i x, P i x → O i x) (b : D.Big P) (no : ¬∃ i x, D.Least P i x) :
    ∃ F, D.Desc F ∧ ∀ i, D.Smallest P (row F i) := by
  obtain ⟨i,x,h⟩ := o.some sub b
  obtain ⟨x,t,_⟩ := D.pickMass d (cut := fun y => y = y)
    (by intro _ _;code_solve) (fun _ _ _ _ => rfl) ⟨i,x,h,rfl⟩
  let L := fun (_ : Num M) y z => ¬D.V y z
  have r : Transition L := by
    intro _ _ _ _ _ _
    unfold L
    repeat' first | apply D.vDef | code_rule
  have a : Invariant (fun _ => D.Smallest P) := fun _ u => D.smallestDef d u
  obtain ⟨F,_,v⟩ := dc (P := fun _ => D.Smallest P) (L := L) (R := x) a r t (by
    intro _ y m
    have e : ∃ j z, D.Elig P j z ∧ ¬D.V y z := by
      apply Classical.byContradiction
      intro f
      obtain ⟨k,g⟩ := m.1
      exact no ⟨k,y,g,fun j z l => Classical.byContradiction (fun w => f ⟨j,z,l,w⟩)⟩
    exact D.pickMass d (cut := fun z => ¬D.V y z)
      (by intro _ _; repeat' first | apply D.vDef | code_rule)
      (fun _ _ s l u => s (D.vt u l)) e)
  exact ⟨F,D.descSteps (fun i => (v i).2),fun i => (v i).1⟩

end Gap
end Inner
#print axioms Inner.Gap.Origins.descending

end IHMS2.Internal.Chart
