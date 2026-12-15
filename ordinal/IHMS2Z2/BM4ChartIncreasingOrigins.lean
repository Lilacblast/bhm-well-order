import IHMS2Z2.BM4ChartEscape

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

variable {D}

theorem Origins.thin (o : D.Origins O) (s : D.Bad F)
    (e : ∀ n, O (get A n) (row F n)) :
    ∃ B : Obj hM X, Inc B ∧ ∀ i j, below i j → below (get A (get B i)) (get A (get B j)) := by
  let L := fun (_ : Num M) (R S : Obj hM X) =>
    below (read R) (read S) ∧ below (get A (read R)) (get A (read S))
  have d : Transition L := by
    intro _ _ _ _ _ _
    unfold L
    code_solve
  have c : Invariant (fun _ (_ : Obj hM X) => zero M = zero M) := by
    intro _ _ _ _; code_solve
  obtain ⟨B,_,w⟩ := dc (L := L) (P := fun _ _ => zero M = zero M)
    (R := A) c d rfl (by
      intro _ R _
      obtain ⟨b,r⟩ := o.escape s (get A (read R))
      obtain ⟨j,u,v⟩ := Limits.above hM b (read R)
      refine ⟨token hM X j,rfl,?_⟩
      unfold L
      rw [read_token]
      exact ⟨v,r _ u _ (e j)⟩)
  obtain ⟨C,g⟩ := subnums A B
  have x : Inc C := incOfSteps C (by intro i;rw [g,g];exact (w i).2.2)
  refine ⟨B,incOfSteps B (fun i => (w i).2.1),fun i j l => ?_⟩
  rw [←g,←g]
  exact x i j l

theorem Desc.bad (s : D.Desc F) : D.Bad F := fun i j l e => s i j l (D.sound e)

theorem descSteps (D : Gap hM X) (e : ∀ n, ¬D.V (row F n) (row F (succ n))) :
    D.Desc F := by
  intro i
  have d : Closed hM X (fun j => below i j → ¬D.V (row F i) (row F j)) := by
    unfold Closed
    repeat' first | apply D.vDef | code_rule
  apply d.ambient.ind hM
  · exact fun l => (below_zero hM _ l).elim
  intro j ih l
  rcases (below_succ hM _ _).mp l with k|rfl
  · exact fun v => ih k (D.vt v ((D.cmp _ _).resolve_left (e j)))
  · exact e _

theorem Desc.subseq (s : D.Desc F) (a : Inc A)
    (r : ∀ i, row B i = row F (get A i)) : D.Desc B := by
  intro i j l
  rw [r,r]
  exact s _ _ (a i j l)

theorem Origins.thinElig (o : D.Origins O)
    (d : Invariant P) (sub : ∀ i x, P i x → O i x)
    (s : D.Desc F) (e : ∀ n, ∃ i, D.Elig P i (row F n)) :
    ∃ A B : Obj hM X, Inc A ∧
      (∀ i j, below i j → below (get B i) (get B j)) ∧
      ∀ i, D.Elig P (get B i) (row F (get A i)) := by
  obtain ⟨R,w⟩ := chooseNumbers (hM := hM) (X := X)
    (P := fun n i => D.Elig P i (row F n))
    (by apply D.eligDef d <;> code_solve) e
  obtain ⟨A,a,b⟩ := o.thin (A := R) s.bad (fun n => sub _ _ (w n).1)
  obtain ⟨B,l⟩ := subnums R A
  exact ⟨A,B,a,fun i j h => by rw [l,l];exact b i j h,fun i => by rw [l];exact w _⟩

end Gap
end Inner
#print axioms Inner.Gap.Origins.thinElig

end IHMS2.Internal.Chart
