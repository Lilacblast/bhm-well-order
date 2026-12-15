import IHMS2Z2.BM4ChartColors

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

noncomputable def idx (A : Obj hM X) := read (left A)
noncomputable def hue (A : Obj hM X) := read (left (right A))
noncomputable def tail (A : Obj hM X) := right (right A)

def Node (r : Num M → Num M → Num M → Prop) (A : Obj hM X) :=
  Large (tail A) ∧ ∀ j, (tail A).has j → below (idx A) j ∧ r (idx A) (hue A) j

def Edge (A B : Obj hM X) :=
  (tail A).has (idx B) ∧ ∀ j, (tail B).has j → (tail A).has j

theorem nodeDef (d : Color hM X r) : Query (Node (hM := hM) (X := X) r) := by
  intro _ _
  unfold Node idx hue tail
  repeat' first | apply largeDef | apply d | pair_rule

theorem edgeDef : Binary (@Edge M hM X) := by
  intro _ _ _ _
  unfold Edge tail idx
  repeat' pair_rule

theorem advance (d : Color hM X r) (cover : Finite r) (w : Large R) :
    ∃ S : Obj hM X, Node r S ∧ R.has (idx S) ∧ ∀ j, (tail S).has j → R.has j := by
  obtain ⟨i,_,m⟩ := w (zero M)
  obtain ⟨k,T,t,f⟩ := persistent d cover w i
  refine ⟨couple (token hM X i) (couple (token hM X k) T),?_⟩
  simp only [Node,tail,idx,hue,left_couple,right_couple,read_token]
  exact ⟨⟨t,fun j h => (f j h).2⟩,m,fun j h => (f j h).1⟩

theorem walk (d : Color hM X r) (cover : Finite r) :
    ∃ F : Obj hM X, ∀ i, Node r (row F i) ∧ Edge (row F i) (row F (succ i)) := by
  have full : Closed hM X (fun _ => True) := by unfold Closed;code_solve
  obtain ⟨R,e⟩ := full.make
  obtain ⟨S,s,_⟩ := advance d cover (R := R) (fun n => ⟨_,self_succ hM n,(e _).mpr trivial⟩)
  have l : Transition (fun _ => @Edge M hM X) := fun _ a b => edgeDef a b
  have q : Invariant (fun _ => Node (hM := hM) (X := X) r) := fun _ a => nodeDef d a
  obtain ⟨F,_,t⟩ := dc (P := fun _ => Node r) (L := fun _ => Edge) q l s
    (fun _ _ a => advance d cover a.1)
  exact ⟨F,t⟩

theorem later (e : ∀ i, Edge (row F i) (row F (succ i))) (i : Num M) :
    ∀ j, below i j → Edge (row F i) (row F j) := by
  have d : Closed hM X (fun j => below i j → Edge (row F i) (row F j)) := by
    unfold Closed
    repeat' first | apply edgeDef | code_rule
  apply d.ambient.ind hM
  · exact fun h => (below_zero hM _ h).elim
  intro j ih l
  rcases (below_succ hM _ _).mp l with h|rfl
  · exact ⟨(ih h).2 _ (e j).1,fun k v => (ih h).2 _ ((e j).2 _ v)⟩
  · exact e _

theorem diagonal (d : Color hM X r) (cover : Finite r) :
    ∃ A B : Obj hM X, Inc A ∧ ∀ i j, below i j → r (get A i) (get B i) (get A j) := by
  obtain ⟨F,s⟩ := walk d cover
  obtain ⟨A,a⟩ := tabulateNum (X := X) (hM := hM) (f := fun i => idx (row F i))
    (by unfold idx;repeat' pair_rule)
  obtain ⟨B,b⟩ := tabulateNum (X := X) (hM := hM) (f := fun i => hue (row F i))
    (by unfold hue;repeat' pair_rule)
  have w (i j) (l : below i j) :=
    (s i).1.2 _ (later (F := F) (fun n => (s n).2) _ _ l).1
  refine ⟨A,B,?_,?_⟩
  · intro i j l
    rw [a,a]
    exact (w i j l).1
  · intro i j l
    rw [a,b,a]
    exact (w i j l).2

end Seq
end Inner
#print axioms Inner.Seq.diagonal

end IHMS2.Internal.Chart
