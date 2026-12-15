import IHMS2Z2.BM4ChartDependentChoice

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

theorem chooseAll {P : Num M → SetOf hM X → Prop} (a : Invariant P)
    (e : ∀ n, ∃ S, P n S) : ∃ W, ∀ n, P n (row W n) := by
  let Z := decode X (bot hM)
  have d : Transition (fun n _ S => P n S) := fun b _ s => a b s
  obtain ⟨W,_,k⟩ := Transition.extend (L := fun n _ S => P n S) d Z (fun n _ _ => e n)
  have f : SetExpr X (fun v : OrdType hM => row W (succ (number v))) := by inner_solve
  obtain ⟨V,g⟩ := tabulate (f := fun n => row W (succ n)) f
  exact ⟨V,fun n => by rw [g];exact (k n).1⟩

def Binary (B : SetOf hM X → SetOf hM X → Prop) :=
  ∀ {U V : OrdType hM → SetOf hM X}, SetExpr X U → SetExpr X V → Form X (fun v => B (U v) (V v))

def NoFall (B : SetOf hM X → SetOf hM X → Prop) :=
  ∀ W, (∀ i, B (row W (succ i)) (row W i)) → False

theorem NoFall.ind {B : SetOf hM X → SetOf hM X → Prop} (b : Binary B) (w : NoFall B)
    {P : SetOf hM X → Prop} (d : Query P)
    (s : ∀ R, (∀ S, B S R → P S) → P R) : ∀ R, P R := by
  intro R
  apply Classical.byContradiction
  intro e
  have a : Invariant (fun _ U => ¬P U) := fun _ u => (d u).not
  have t : Transition (fun _ U V => B V U) := fun _ x y => b y x
  have step (_n : Num M) (U) (l : ¬P U) : ∃ V, ¬P V ∧ B V U := by
    apply Classical.byContradiction
    exact fun f => l (s U fun V h => Classical.byContradiction fun g => f ⟨V,g,h⟩)
  obtain ⟨W,_,z⟩ := dc (P := fun _ T => ¬P T) (L := fun _ U V => B V U) a t e step
  exact w W (fun n => (z n).2)

theorem Before.noFall (hM : Theory.Models M Z2) (X : Real M) :
    NoFall (@Before M hM X) := by
  intro W e
  have d : Query (fun U => ∃ n, row W n = U) := by
    apply Query.ofCodes
    inner_solve
  obtain ⟨V,⟨i,rfl⟩,s⟩ := Query.min (P := fun U => ∃ n, row W n = U) d ⟨_,zero M,rfl⟩
  exact (s _ ⟨succ i,rfl⟩).elim (e i).ne (fun l => Before.irrefl _ ((e i).trans l))

theorem diagonal (R : SetOf hM X) : ∃ S, ¬∃ i, row R i = S := by
  obtain ⟨S,h⟩ := Closed.make (hM := hM) (X := X) (p := fun n => ¬(row R n).has n)
    (by unfold Closed; inner_solve)
  refine ⟨S,?_⟩
  rintro ⟨i,e⟩
  have w := h i
  rw [e] at w
  exact (fun x => (w.mp x) x) (w.mpr (fun x => (w.mp x) x))

end Inner

#print axioms Inner.chooseAll
#print axioms Inner.NoFall.ind
#print axioms Inner.Before.noFall

end IHMS2.Internal.Chart
