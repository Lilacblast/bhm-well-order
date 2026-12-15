import IHMS2Z2.BM4ChartHistory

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

theorem Transition.sequence (d : Transition L) (R : SetOf hM X)
    (u : ∀ {n R S T}, L n R S → L n R T → S = T)
    (step : ∀ n T, Track L R n T → ∃ S, L n (row T n) S) :
    ∃ W, row W (zero M) = R ∧ ∀ n, L n (row W n) (row W (succ n)) := by
  let p := fun i j => ∃ T, Track L R i T ∧ (row T i).has j
  have a : Form X (fun v : OrdType hM => p (number (fst v)) (number (snd v))) := by
    unfold p
    repeat' first | apply Transition.track d | inner_rule
  obtain ⟨W,h⟩ := rows a
  have eq (i T) (t : Track L R i T) : row W i = row T i := by
    apply SetOf.ext
    intro j
    rw [h]
    constructor
    · rintro ⟨V,v,g⟩
      rw [←Transition.unique d u R i V T v t]
      exact g
    · exact fun g => ⟨T,t,g⟩
  obtain ⟨U,r⟩ := Track.start L R
  refine ⟨W,(eq _ U r).trans r.1,fun i => ?_⟩
  obtain ⟨T,t⟩ := Transition.path d R step (succ i)
  rw [eq i _ t.prev,eq _ _ t]
  exact t.last

theorem Track.forget (t : Track (Pick L) R n T) : Track L R n T :=
  ⟨t.1,fun k l => (t.2 k l).1⟩

theorem Transition.extend (d : Transition L) (R : SetOf hM X)
    (step : ∀ n T, Track L R n T → ∃ S, L n (row T n) S) :
    ∃ W, row W (zero M) = R ∧ ∀ n, Pick L n (row W n) (row W (succ n)) := by
  apply Transition.sequence (L := Pick L) (Transition.pick d) R (fun x y => Pick.single x y)
  exact fun n T t => Transition.take d (step n T t.forget)

def Invariant (P : Num M → SetOf hM X → Prop) :=
  ∀ {f : OrdType hM → Num M} {U : OrdType hM → SetOf hM X},
    NumExpr X f → SetExpr X U → Form X (fun v => P (f v) (U v))

theorem Transition.invariant {P : Num M → SetOf hM X → Prop} (d : Transition L)
    (a : Invariant P) (r : P (zero M) R)
    (b : ∀ n T S, P n T → L n T S → P (succ n) S) :
    ∀ n T, Track L R n T → P n (row T n) := by
  have e : Closed hM X (fun n => ∀ T, Track L R n T → P n (row T n)) := by
    unfold Closed
    repeat' first | apply Transition.track d | apply a | inner_rule
  apply e.ambient.ind hM
  · intro T t
    rw [t.1]
    exact r
  · exact fun n ih T t => b n _ _ (ih T t.prev) t.last

/-- Dependent choice on the inner reals. Both the initial predicate and the
    transition may depend on a number. The output is a single inner real. -/
theorem dc {P : Num M → SetOf hM X → Prop} (a : Invariant P) (d : Transition L)
    (r : P (zero M) R)
    (next : ∀ n T, P n T → ∃ S, P (succ n) S ∧ L n T S) :
    ∃ W, row W (zero M) = R ∧ ∀ n, P n (row W n) ∧ L n (row W n) (row W (succ n)) := by
  let H := fun n T S => P (succ n) S ∧ L n T S
  have g : Transition H := by
    intro f U V b u v
    exact (a (NumExpr.succ (f := f) b) v).and (d b u v)
  have step := Transition.invariant (L := H) g a r (fun _ _ _ _ k => k.1)
  obtain ⟨W,e,h⟩ := Transition.extend (L := H) g R (fun n T w => next n _ (step _ _ w))
  refine ⟨W,e,fun n => ⟨?_,(h n).1.2⟩⟩
  exact step _ _ ⟨e,fun k _ => (h k).1⟩

end Inner

#print axioms Inner.Transition.extend
#print axioms Inner.dc

end IHMS2.Internal.Chart
