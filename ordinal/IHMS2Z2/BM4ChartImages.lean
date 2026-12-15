import IHMS2Z2.BM4ChartAbsorption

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

namespace View
variable (O : View hM X)
variable {A : Obj hM X → Prop}
variable {B C F Y Z s' p' x' y' z' t' d' : Obj hM X}

variable {O}

namespace Facts
variable (h : O.Facts A)


theorem imageBad (t : h.problem.Bad F) (b : Seq.Thin O.E B)
    (m : ∀ i, Images O.step F (row B i)) :
    h.problem.Bad B ∧ ∀ j, ∃ i, h.problem.step (row F i) (row B j) := by
  have a := h.inside t
  constructor
  · apply h.bad _ b
    intro j
    obtain ⟨i,w⟩ := m j
    exact h.closed (a i) w
  intro j
  obtain ⟨i,w⟩ := m j
  exact ⟨i,a i,w⟩

theorem images (r : O.Recovery A) : h.problem.Images := by
  intro F t
  apply Classical.byContradiction
  intro no
  have s := h.inside t
  have w : Well O.E (Images O.step F) := by
    intro G m b
    exact no ⟨G,h.imageBad t b m⟩
  have v : Seq.Robust hM X (fun i j => O.V (row F i) (row F j)) := by
    intro I _ g
    obtain ⟨G,e⟩ := subseq F I
    apply r G (fun i => by rw [e];exact s _) _ (by intro i j l;rw [e,e];exact g _ _ l)
    intro Y m b
    apply w Y _ (fun i j u a => b _ _ u a.1)
    intro j
    obtain ⟨i,k⟩ := m j
    rw [e] at k
    exact ⟨_,k⟩
  obtain ⟨K,d,z,f,m⟩ := h.covers F s
  have dom := Seq.robustDom O.eDef d z (by
    intro G a
    apply w G
    intro j
    obtain ⟨i,u⟩ := a j
    exact ⟨i,f _ _ u⟩)
  have q : Seq.Test hM X (fun i j => O.V (row F i) (row F j)) := by
    intro _ _ _ _
    apply O.vDef <;> code_solve
  obtain ⟨i,j,l,t',g⟩ := Seq.product q v dom
  exact h.thin t i j l (m i j t' g)

theorem descendImages (r : O.Recovery A) (d : h.problem.Desc F) :
    ∃ G : Obj hM X, (∀ j, Images O.step F (row G j)) ∧ Seq.Thin O.V G := by
  apply Classical.byContradiction
  intro g
  exact r F (h.source d) (fun G m b => g ⟨G,m,b⟩) (h.strict d)

end Facts
end View
end Inner
#print axioms Inner.View.Facts.images

end IHMS2.Internal.Chart
