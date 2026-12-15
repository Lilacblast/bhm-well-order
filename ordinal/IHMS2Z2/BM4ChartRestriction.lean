import IHMS2Z2.BM4ChartObservations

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

namespace View
variable (O : View hM X)
variable {A : Obj hM X → Prop}
variable {B C F Y Z s' p' x' y' z' t' d' : Obj hM X}

def guard (A : Obj hM X → Prop) (E : Obj hM X → Obj hM X → Prop) (x y : Obj hM X) :=
  A x → A y ∧ E x y

def link (A : Obj hM X → Prop) (x y : Obj hM X) := A x ∧ O.step x y

theorem guardDef {E : Obj hM X → Obj hM X → Prop} (a : Query A) (b : Binary E) :
    Binary (guard A E) := by
  intro _ _ _ _
  unfold guard
  repeat' first | apply a | apply b | code_rule

theorem linkDef (a : Query A) : Binary (O.link A) := by
  intro _ _ _ _
  unfold link
  repeat' first | apply a | apply O.stepDef | code_rule

variable {O}
namespace Facts
variable (h : O.Facts A)

def problem (h : O.Facts A) : Problem hM X where
  E := guard A O.E
  V := guard A O.V
  mass := O.mass
  step := O.link A
  eDef := guardDef h.defn O.eDef
  vDef := guardDef h.defn O.vDef
  massDef := O.massDef
  stepDef := O.linkDef h.defn
  total := by
    intro x y
    by_cases l : A x
    · by_cases r : A y
      · exact (O.cmp x y).imp (fun e _ => ⟨r,e⟩) (fun e _ => ⟨l,e⟩)
      · exact .inr (fun a => (r a).elim)
    · exact .inl (fun a => (l a).elim)
  trans := by
    intro x y z u v a
    obtain ⟨b,s⟩ := u a
    obtain ⟨c,t⟩ := v b
    exact ⟨c,O.vt s t⟩
  sound := fun {_ _} e a => ⟨(e a).1,(e a).2.1⟩
  decr := fun {_ _} s => h.decr s.1 s.2

theorem inside (t : h.problem.Bad F) : Local A F := by
  intro i
  apply Classical.byContradiction
  intro b
  exact t _ _ (self_succ hM i) (fun s => (b s).elim)

theorem thin (t : h.problem.Bad F) : Seq.Thin O.E F :=
  fun i j l g => t i j l (fun _ => ⟨h.inside t j,g⟩)

theorem bad (m : Local A F) (t : Seq.Thin O.E F) : h.problem.Bad F :=
  fun i j l g => t i j l (g (m i)).2

theorem desc (m : Local A F) (t : Seq.Thin O.V F) : h.problem.Desc F :=
  fun i j l g => t i j l (g (m i)).2

theorem source (t : h.problem.Desc F) : Local A F :=
  h.inside (fun i j l e => t i j l (h.problem.sound e))

theorem strict (t : h.problem.Desc F) : Seq.Thin O.V F :=
  fun i j l g => t i j l (fun _ => ⟨h.source t j,g⟩)

end Facts
end View
end Inner
#print axioms Inner.View.Facts.problem
#print axioms Inner.View.Facts.strict

end IHMS2.Internal.Chart
