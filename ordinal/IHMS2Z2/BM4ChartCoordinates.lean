import IHMS2Z2.BM4ChartScales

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

variable {A B C D F G Y Z : Obj hM X}
variable {E H : Obj hM X → Obj hM X → Prop}

structure Coordinates (hM : Theory.Models M Z2) (X : Real M) where
  atPos : Num M → Scale hM X
  defn : Transition (fun n => (atPos n).le)

namespace Coordinates
variable (P : Coordinates hM X)

def Prefix (n : Num M) (A B : Obj hM X) :=
  ∀ i, below i n → (P.atPos i).le A B

def Compare (A B : Obj hM X) :=
  ∀ i, P.Prefix i B A → (P.atPos i).le A B

theorem preDef {v : OrdType hM → Num M} (a : NumExpr X v)
    (s : SetExpr X U) (t : SetExpr X V) :
    Form X (fun w => P.Prefix (v w) (U w) (V w)) := by
  unfold Prefix
  repeat' first | apply P.defn | code_rule

theorem cmpDef : Binary P.Compare := by
  intro _ _ _ _
  unfold Compare
  repeat' first | apply P.preDef | apply P.defn | code_rule

theorem total (A B : Obj hM X) : P.Compare A B ∨ P.Compare B A := by
  apply Classical.or_iff_not_imp_left.mpr
  intro h i t
  apply Classical.byContradiction
  intro w
  apply h
  intro j p
  rcases below_trichotomy hM j i with l|rfl|l
  · exact t j l
  · exact ((P.atPos _).total _ _).resolve_right w
  · exact (w (p _ l)).elim

theorem through (e : P.Compare A B) (s : P.Compare B C) (r : P.Prefix n C A) :
    P.Prefix n B A ∧ P.Prefix n C B := by
  have d : Closed hM X (fun i => below i n →
      (P.atPos i).le B A ∧ (P.atPos i).le C B) := by
    unfold Closed
    repeat' first | apply P.defn | code_rule
  have aux : ∀ i, below i n → (P.atPos i).le B A ∧ (P.atPos i).le C B := by
    apply Classical.byContradiction
    intro h
    have t : Closed hM X (fun i => ¬ (below i n →
        (P.atPos i).le B A ∧ (P.atPos i).le C B)) := Scheme.not d
    obtain ⟨i,f,k⟩ := t.ambient.min hM (Classical.byContradiction
      (fun g => h fun j => Classical.byContradiction fun m => g ⟨j,m⟩))
    apply f
    intro u
    have p (j) (l : below j i) : (P.atPos j).le B A ∧ (P.atPos j).le C B :=
      (Classical.byContradiction (k j l)) (below_trans hM l u)
    exact ⟨(P.atPos i).tr (s _ fun j l => (p j l).2) (r i u),
      (P.atPos i).tr (r i u) (e _ fun j l => (p j l).1)⟩
  exact ⟨fun j l => (aux j l).1,fun j l => (aux j l).2⟩

def order : Scale hM X where
  le := P.Compare
  defn := P.cmpDef
  total := P.total
  tr := by
    intro x y z e s i r
    have a := P.through e s r
    exact (P.atPos i).tr (e i a.1) (s i a.2)

theorem tie (A B : Obj hM X) : P.order.Tie A B ↔ ∀ i, (P.atPos i).Tie A B := by
  constructor
  · rintro ⟨a,b⟩ i
    have c := P.through (n := i) a b (fun j _ => (P.atPos j).refl _)
    exact ⟨a i c.1,b i c.2⟩
  exact fun t => ⟨fun i _ => (t i).1,fun i _ => (t i).2⟩

theorem prefixes (w : ∀ i, Whole (P.atPos i).le) (n : Num M) : Whole (P.Prefix n) := by
  have d : Closed hM X (fun m => Whole (P.Prefix m)) := by
    unfold Closed Whole Well Seq.Thin
    repeat' first | apply P.preDef | code_rule
  refine d.ambient.ind hM ?_ ?_ n
  · intro F _ b
    exact b _ _ (self_succ hM (zero M)) (fun i l => (below_zero hM i l).elim)
  intro i ih
  have e : Binary (P.Prefix i) := by intro _ _ _ _;apply P.preDef <;> code_solve
  apply Well.change (Whole.combine ih e (w i))
  intro x y _ _ v j l
  rcases (below_succ hM _ _).mp l with a|rfl
  · exact v.1 _ a
  exact v.2

end Coordinates
end Inner

#print axioms Inner.Coordinates.order
#print axioms Inner.Coordinates.prefixes

end IHMS2.Internal.Chart
