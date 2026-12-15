import IHMS2Z2.BM4ChartRamsey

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

namespace Seq
variable {A B C F Y Z : Obj hM X}
variable {r : Num M → Num M → Num M → Prop} {q : Num M → Num M → Prop}
variable {a b c : Num M}
variable {l : OrdType hM → Num M}

def Thin (R : Obj hM X → Obj hM X → Prop) (F : Obj hM X) :=
  ∀ i j, below i j → ¬R (row F i) (row F j)

def Dom (R : Obj hM X → Obj hM X → Prop) (u v : Obj hM X → Prop) :=
  ∀ x, u x → ∃ y, v y ∧ R x y

def Bounded (u : Obj hM X → Prop) :=
  ∃ (T : Obj hM X) (n : Num M), ∀ x, u x → ∃ k, below k n ∧ row T k = x

variable {E : Obj hM X → Obj hM X → Prop} {P : Num M → Obj hM X → Prop}

theorem bounds (d : Invariant P) (b : ∀ i, Bounded (P i)) :
    ∃ F : Obj hM X, ∀ i, ∃ n, ∀ x, P i x → ∃ k, below k n ∧ row (row F i) k = x := by
  let w := fun i T => ∃ n, ∀ x, P i x → ∃ k, below k n ∧ row T k = x
  have t : Invariant w := by
    intro _ _ _ _
    unfold w
    repeat' first | apply d | code_rule
  exact chooseAll (P := w) t b

theorem noBadDom (e : Binary E) (d : Invariant P) (b : ∀ i, Bounded (P i))
    (w : ∀ G, (∀ i, ∃ j, P j (row G i)) → ¬Thin E G) :
    ¬∀ i j, below i j → ¬Dom E (P i) (P j) := by
  intro h
  obtain ⟨T,t⟩ := bounds d b
  let p := fun i k j => P i (row (row T i) k) ∧
    ∀ y, P j y → ¬E (row (row T i) k) y
  have s : Color hM X p := by
    intro _ _ _ _ _ _
    unfold p
    repeat' first | apply d | apply e | code_rule
  have a : Finite p := by
    intro i
    obtain ⟨n,c⟩ := t i
    refine ⟨n,fun j l => ?_⟩
    apply Classical.byContradiction
    intro r
    apply h i j l
    intro x m
    obtain ⟨k,z,rfl⟩ := c x m
    apply Classical.byContradiction
    intro g
    exact r ⟨k,z,m,fun y u v => g ⟨y,u,v⟩⟩
  obtain ⟨A,B,_,v⟩ := diagonal s a
  obtain ⟨G,g⟩ := tabulate (f := fun i => row (row T (get A i)) (get B i)) (by code_solve)
  have m (i) : P (get A i) (row G i) := by
    rw [g]
    exact (v i _ (self_succ hM i)).1
  apply w G (fun i => ⟨_,m i⟩)
  intro i j l
  rw [g i]
  exact (v i j l).2 _ (m j)

theorem robustDom (e : Binary E) (d : Invariant P) (b : ∀ i, Bounded (P i))
    (w : ∀ G, (∀ i, ∃ j, P j (row G i)) → ¬Thin E G) :
    Robust hM X (fun i j => Dom E (P i) (P j)) := by
  intro A _
  have q : Invariant (fun i => P (get A i)) := by
    intro _ _ _ _
    apply d <;> code_solve
  apply noBadDom e q (fun i => b _)
  intro G g
  refine w G (fun i => ?_)
  obtain ⟨j,u⟩ := g i
  exact ⟨_,u⟩

theorem domDef {pts : Obj hM X → Obj hM X → Prop} (d : Binary pts) (e : Binary E) :
    Binary (fun R S => Dom E (pts R) (pts S)) := by
  intro _ _ _ _
  unfold Dom
  repeat' first | apply d | apply e | code_rule

end Seq
end Inner
#print axioms Inner.Seq.robustDom

end IHMS2.Internal.Chart
