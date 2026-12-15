import IHMS2Z2.BM4ChartImages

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


theorem stepStream (r : O.Recovery A) (d : h.problem.Desc F) :
    ∃ I G : Obj hM X, Inc I ∧ Seq.Thin O.V G ∧
      (∀ i, O.step (row F (get I i)) (row G i)) := by
  obtain ⟨G,m,b⟩ := h.descendImages r d
  have a := h.source d
  obtain ⟨K,k⟩ := chooseNumbers (hM := hM) (X := X)
    (P := fun j i => O.step (row F i) (row G j))
    (by apply O.stepDef <;> code_solve) m
  have old := h.problem.origins h.absorption h.small F
  have s := h.bad (F := G) (fun i => h.closed (a _) (k i)) (fun i j l w => b i j l w.1)
  obtain ⟨B,u,t⟩ := old.thin (A := K) (F := G) s (fun i =>
    .inr (Path.one (show h.problem.step _ _ from ⟨a _,k i⟩)))
  obtain ⟨I,g⟩ := subnums K B
  obtain ⟨Y,y⟩ := subseq G B
  refine ⟨I,Y,?_,?_,?_⟩
  · intro i j l;rw [g,g];exact t i j l
  · intro i j l;rw [y,y];exact b _ _ (u i j l)
  · intro i;rw [g,y];exact k _

theorem choice (r : O.Recovery A) : h.problem.ChoiceOfStep := by
  intro F d
  obtain ⟨I,G,f,t,s⟩ := h.stepStream r d
  have q : Closed hM X (fun i => O.V (row F (get I i)) (row G i)) := by
    unfold Closed
    apply O.vDef <;> code_solve
  obtain ⟨B,b,p⟩ := Seq.split q
  obtain ⟨J,j⟩ := subnums I B
  obtain ⟨Y,y⟩ := subseq G B
  have a := h.source d
  have k : Inc J := incSub f b j
  refine ⟨J,Y,k,h.desc ?_ ?_,?_,?_⟩
  · intro i;rw [y];exact h.closed (a _) (s _)
  · intro i l u;rw [y,y];exact t _ _ (b _ _ u)
  · intro i
    rw [j,y]
    exact ⟨a _,s _⟩
  · intro i l z w v
    rw [j,y] at v
    rw [j]
    have c := b i l w
    have u := h.strict d _ _ (f _ _ c)
    rcases p with p|p
    · exact h.upCase (a _) (a _) (s _) u (t _ _ c) (p i) (p l) v
    exact h.downCase (a _) (a _) u (p l) v

include h in
theorem localRecovery (r : O.Recovery A) : Well O.V A := by
  intro F m b
  have g := h.desc m b
  exact h.problem.selectiveGap h.small h.absorption (h.images r) (h.choice r) _
    (fun i j l e => g i j l (h.problem.sound e))

end Facts
end View
end Inner
#print axioms Inner.View.Facts.choice
#print axioms Inner.View.Facts.localRecovery

end IHMS2.Internal.Chart
