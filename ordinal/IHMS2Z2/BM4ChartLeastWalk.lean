import IHMS2Z2.BM4ChartHistories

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

theorem Origins.advance (o : D.Origins O) (d : Invariant P)
    (sub : ∀ i x, P i x → O i x) (select : D.Select)
    (n : Num M) (R : Obj hM X) (t : D.Stuck P n R) :
    ∃ S, D.Stuck P (succ n) S ∧ D.Move P n R S := by
  have e : ∃ i x, D.Least (D.Resid P n R) i x := by
    apply Classical.byContradiction
    exact fun h => t.2 (o.noLeast (D.residDef d n R) (fun _ _ a => sub _ _ a.1) select t.1 h)
  obtain ⟨i,x,l⟩ := e
  obtain ⟨Y,a,b⟩ := store i x
  obtain ⟨S,r,w⟩ := patch R n Y
  refine ⟨S,?_,(fun j g => (w _ (below_ne hM g)).symm),?_⟩
  · unfold Stuck
    rw [D.residNext,D.residPrefix (R := S) (S := R) P
      (fun j g => w _ (below_ne hM g)),r,a,b]
    exact ⟨l.1.2,fun s => t.2 (D.prepend l s)⟩
  · rw [r,a,b]
    exact l

theorem moveStable (e : ∀ n, D.Move P n (row F n) (row F (succ n))) (i : Num M) :
    ∀ j, below i j → row (row F (succ i)) i = row (row F j) i := by
  have d : Closed hM X (fun j => below i j → row (row F (succ i)) i = row (row F j) i) := by
    unfold Closed
    code_solve
  apply d.ambient.ind hM
  · exact fun g => (below_zero hM _ g).elim
  intro j ih l
  rcases (below_succ hM i j).mp l with u|rfl
  · exact (ih u).trans ((e j).1 i u)
  · rfl

def Trace (D : Gap hM X) (P : Pool hM X) (Y : Obj hM X) :=
  ∀ n, D.Least (D.Resid P n Y) (addr (row Y n)) (payload (row Y n))

theorem Origins.walk (o : D.Origins O) (d : Invariant P)
    (sub : ∀ i x, P i x → O i x) (select : D.Select)
    (b : D.Big P) (h : ¬D.Solved P) : ∃ Y, D.Trace P Y := by
  let R := D.vacant
  have w : D.Resid P (zero M) R = P := by
    funext j x
    exact propext ⟨fun a => a.1,fun a => ⟨a,fun _ l => (below_zero hM _ l).elim⟩⟩
  have t : D.Stuck P (zero M) R := by unfold Stuck; rw [w];exact ⟨b,h⟩
  obtain ⟨F,_,f⟩ := dc (P := D.Stuck P) (L := D.Move P)
    (D.stuckDef d) (D.moveDef d) t (o.advance d sub select)
  obtain ⟨Y,r⟩ := Limits.diagExists F
  have g (n) := (f n).2
  refine ⟨Y,fun n => ?_⟩
  have prior : ∀ i, below i n → row Y i = row (row F n) i :=
    fun i l => (r i).trans (moveStable g i n l)
  rw [D.residPrefix P prior,r]
  exact (g n).2

end Gap
end Inner

#print axioms Inner.Gap.Origins.walk

end IHMS2.Internal.Chart
