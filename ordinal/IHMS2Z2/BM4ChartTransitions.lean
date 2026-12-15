import IHMS2Z2.BM4ChartRows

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

def Transition (L : Num M → SetOf hM X → SetOf hM X → Prop) :=
  ∀ {f : OrdType hM → Num M} {U V : OrdType hM → SetOf hM X},
    NumExpr X f → SetExpr X U → SetExpr X V → Form X (fun x => L (f x) (U x) (V x))

def Pick (L : Num M → SetOf hM X → SetOf hM X → Prop) (n : Num M) (U V : SetOf hM X) :=
  L n U V ∧ ∀ W, L n U W → ¬Before W V

theorem Transition.pick (d : Transition L) : Transition (Pick L) := by
  intro f U V k a b
  unfold Pick
  apply Scheme.and
  · exact d k a b
  apply Form.allS
  apply Scheme.imp
  · apply d
    · exact NumExpr.pull (f := f) k (input X).fst
    · exact SetExpr.pull (U := U) a (input X).fst
    · inner_solve
  apply Scheme.not
  apply SetExpr.before
  · inner_solve
  · exact SetExpr.pull (U := V) b (input X).fst

theorem Transition.take {U' : SetOf hM X} (d : Transition L) (e : ∃ V, L n U' V) :
    ∃ V, Pick L n U' V := by
  have a : Query (L n U') := by
    intro V t
    apply d
    · inner_solve
    · inner_solve
    · exact t
  obtain ⟨V,j,w⟩ := Query.min (P := L n U') a e
  refine ⟨V,j,fun Y k z => ?_⟩
  exact (w Y k).elim z.ne (fun v => Before.irrefl _ (z.trans v))

theorem Pick.single (a : Pick L n R S) (b : Pick L n R T) : S = T := by
  rcases Before.tri S T with l|e|l
  · exact (b.2 _ a.1 l).elim
  · exact e
  · exact (a.2 _ b.1 l).elim

theorem update (R : SetOf hM X) (n : Num M) (S : SetOf hM X) :
    ∃ T, row T n = S ∧ ∀ k, below k n → row T k = row R k := by
  obtain ⟨T,t⟩ := rows (X := X) (hM := hM)
    (p := fun i j => (i = n ∧ S.has j) ∨ (¬i = n ∧ (row R i).has j)) (by inner_solve)
  refine ⟨T,SetOf.ext (fun j => ?_),fun k l => SetOf.ext (fun j => ?_)⟩
  · simp only [t,true_and,not_true,false_and,or_false]
  · have w : k ≠ n := fun e => below_irrefl hM n (e ▸ l)
    simp only [t,w,false_and,not_false_eq_true,true_and,false_or]

theorem self_succ (hM : Theory.Models M Z2) (n : Num M) : below n (succ n) :=
  (below_succ hM _ _).mpr (.inr rfl)

include hM in
theorem succ_mono (l : below n m) : below (succ n) (succ m) := by
  rcases below_trichotomy hM (succ n) m with u|e|u
  · exact (below_succ hM _ _).mpr (.inl u)
  · rw [e];exact self_succ hM _
  rcases (below_succ hM _ _).mp u with w|e
  · exact (below_irrefl hM _ (below_trans hM l w)).elim
  · exact (below_irrefl hM n (e ▸ l)).elim

theorem zero_below (hM : Theory.Models M Z2) (n : Num M) : below (zero M) (succ n) := by
  apply (below_succ hM _ _).mpr
  exact (below_trichotomy hM _ _).elim .inl fun r => .inr (r.resolve_right (below_zero hM n))

end Inner

#print axioms Inner.Transition.pick
#print axioms Inner.update

end IHMS2.Internal.Chart
