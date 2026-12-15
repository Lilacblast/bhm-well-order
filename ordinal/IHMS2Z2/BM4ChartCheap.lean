import IHMS2Z2.BM4ChartLimits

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

namespace Limits
variable (D : Limits hM X)
variable {good : SetOf hM X → Prop}

theorem cheapExists (d : Query good) (e : ∃ S, good S ∧ D.Improves R S) (n : Num M) :
    ∃ S, D.Cheap good n R S := by
  let p := fun k => ∃ S, good S ∧ D.Improves R S ∧ D.rank (row S n) = k
  have c : Closed hM X p := by
    unfold Closed p
    repeat' first | apply D.improvesDef | apply D.rankDef | apply d | inner_rule
  obtain ⟨S,s,h⟩ := e
  obtain ⟨k,⟨T,t,u,g⟩,b⟩ := c.ambient.min hM ⟨_,_,s,h,rfl⟩
  refine ⟨T,t,u,fun W w r m => ?_⟩
  rw [g] at m
  exact b _ m ⟨_,w,r,rfl⟩

theorem walk (d : Query good) (e : ∃ R, good R)
    (step : ∀ R, good R → ∃ S, good S ∧ D.Improves R S) :
    ∃ W, ∀ n, good (row W n) ∧ D.Cheap good n (row W n) (row W (succ n)) := by
  have a : Invariant (fun _ => good) := fun _ w => d w
  obtain ⟨R,m⟩ := e
  obtain ⟨W,_,g⟩ := dc (P := fun _ => good) (L := D.Cheap good)
    a (D.cheapDef d) m (by
      intro n T t
      obtain ⟨S,s⟩ := D.cheapExists d (step _ t) n
      exact ⟨S,s.1,s⟩)
  exact ⟨_,g⟩

def Walk (good : SetOf hM X → Prop) (W : SetOf hM X) :=
  ∀ n, good (row W n) ∧ D.Cheap good n (row W n) (row W (succ n))

variable {D} {F : SetOf hM X}

theorem Walk.later (e : D.Walk good F) (i : Num M) :
    ∀ j, below i j → D.Improves (row F i) (row F j) := by
  have d : Closed hM X (fun j => below i j → D.Improves (row F i) (row F j)) := by
    unfold Closed
    repeat' first | apply D.improvesDef | inner_rule
  apply d.ambient.ind hM
  · exact fun k => (below_zero hM i k).elim
  intro j ih l
  rcases (below_succ hM i j).mp l with k|rfl
  · exact D.chain (ih k) (e j).2.2.1
  · exact (e _).2.2.1

theorem Walk.fixed (e : D.Walk good F) (l : below n m) :
    row (row F m) n = row (row F (succ n)) n := by
  rcases below_trichotomy hM (succ n) m with k|rfl|k
  · apply Classical.byContradiction
    intro a
    have b := D.drop ((e.later _ _ k).1 n) (Ne.symm a)
    exact (e n).2.2.2 _ (e m).1 (e.later _ _ l) b
  · rfl
  · rcases (below_succ hM _ _).mp k with b|w
    · exact (below_irrefl hM _ (below_trans hM l b)).elim
    · exact (below_irrefl hM n (w ▸ l)).elim

theorem diagExists (F : SetOf hM X) : ∃ L, ∀ n, row L n = row (row F (succ n)) n := by
  apply tabulate
  inner_solve

end Limits
end Inner

#print axioms Inner.Limits.Walk.fixed

end IHMS2.Internal.Chart
