import IHMS2Z2.BM4ChartTransitions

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

def Track (L : Num M → SetOf hM X → SetOf hM X → Prop)
    (R : SetOf hM X) (n : Num M) (T : SetOf hM X) :=
  row T (zero M) = R ∧ ∀ k, below k n → L k (row T k) (row T (succ k))

theorem Transition.track (d : Transition L) (r : SetExpr X U)
    (e : NumExpr X f) (s : SetExpr X V) :
    Form X (fun v => Track L (U v) (f v) (V v)) := by
  unfold Track
  apply Scheme.and
  · apply SetExpr.eq
    · apply SetExpr.row <;> inner_solve
    · exact r
  apply Form.allN
  apply Scheme.imp
  · apply NumExpr.lt
    · inner_solve
    · exact NumExpr.pull (f := f) e (input X).fst
  have a : SetExpr X (fun v => V (fst v)) := SetExpr.pull (U := V) s (input X).fst
  apply d <;> inner_solve

theorem Track.extendsBy (t : Track L R n T) (e : L n (row T n) S) :
    ∃ U, Track L R (succ n) U ∧ row U (succ n) = S := by
  obtain ⟨U,s,w⟩ := update T (succ n) S
  refine ⟨U,⟨(w _ (zero_below hM n)).trans t.1,?_⟩,s⟩
  intro i l
  rw [w i l]
  rcases (below_succ hM i n).mp l with k|rfl
  · rw [w (succ i) (succ_mono (hM := hM) k)]
    exact t.2 _ k
  · rw [s]
    exact e

theorem Track.start (L : Num M → SetOf hM X → SetOf hM X → Prop) (R : SetOf hM X) :
    ∃ T, Track L R (zero M) T := by
  obtain ⟨T,s,_⟩ := update R (zero M) R
  exact ⟨T,s,fun i l => (below_zero hM i l).elim⟩

theorem Track.prev (t : Track L R (succ n) T) : Track L R n T :=
  ⟨t.1,fun k l => t.2 k ((below_succ hM _ _).mpr (.inl l))⟩

theorem Track.last (t : Track L R (succ n) T) :
    L n (row T n) (row T (succ n)) := t.2 _ (self_succ hM n)

theorem Transition.path (d : Transition L) (R : SetOf hM X)
    (step : ∀ n T, Track L R n T → ∃ S, L n (row T n) S) :
    ∀ n, ∃ T, Track L R n T := by
  have a : Closed hM X (fun n => ∃ T, Track L R n T) := by
    unfold Closed
    apply Form.exS
    apply Transition.track d <;> inner_solve
  apply a.ambient.ind hM (Track.start _ _)
  rintro n ⟨T,t⟩
  obtain ⟨S,e⟩ := step _ _ t
  obtain ⟨U,u,_⟩ := t.extendsBy e
  exact ⟨_,u⟩

theorem Transition.unique (d : Transition L)
    (u : ∀ {n R S T}, L n R S → L n R T → S = T) (R : SetOf hM X) :
    ∀ n T U, Track L R n T → Track L R n U → row T n = row U n := by
  have a : Closed hM X (fun n => ∀ T U, Track L R n T → Track L R n U → row T n = row U n) := by
    unfold Closed
    repeat' first | apply Transition.track d | inner_rule
  apply a.ambient.ind hM
  · exact fun _ _ t v => t.1.trans v.1.symm
  intro n ih T U t v
  have e := ih _ _ t.prev v.prev
  exact u t.last (by rw [e]; exact v.last)

end Inner
#print axioms Inner.Transition.unique
#print axioms Inner.Transition.path

end IHMS2.Internal.Chart
