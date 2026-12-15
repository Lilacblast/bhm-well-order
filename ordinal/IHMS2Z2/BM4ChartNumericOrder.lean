import IHMS2Z2.BM4ChartForest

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

def Codes (R : Obj hM X) := R = token hM X (read R)

def CodeLe (r : Num M → Num M → Prop) (R S : Obj hM X) :=
  ¬ r (read S) (read R)

theorem codesDef : Query (@Codes M hM X) := by
  intro _ _
  unfold Codes
  code_solve

theorem codeLeDef {r : Num M → Num M → Prop} (a : Seq.Test hM X r) :
    Binary (CodeLe (hM := hM) (X := X) r) := by
  intro _ _ _ _
  unfold CodeLe
  repeat' first | apply a | code_rule

def relIn (hM : Theory.Models M Z2) (X : Real M) (φ : OpenFormula sig [N,N])
    (x y : Num M) :=
  φ.satisfies (((Env.empty (M := model hM X)).pushFree (sort := N) y).pushFree (sort := N) x)

theorem relInDef (hM : Theory.Models M Z2) (X : Real M) (φ : OpenFormula sig [N,N]) :
    Seq.Test hM X (relIn hM X φ) := by
  intro f g a b
  exact (((AssignmentExpr.const (Env.empty (M := model hM X))).pushFree
    (s := N) (u := g) b).pushFree (s := N) (u := f) a).formula φ

theorem codeSequence (u : ∀ i, ∃ n, R.has (pair i n) ∧ ∀ k, R.has (pair i k) → k = n) (i : Num M) :
    Codes (row R i) ∧ R.has (pair i (get R i)) := by
  obtain ⟨n,e,w⟩ := u i
  have a : row R i = token hM X n := by
    apply SetOf.ext
    intro k
    rw [row_has,has_token]
    exact ⟨w k,fun t => t.symm ▸ e⟩
  unfold Codes get
  rw [a,read_token]
  exact ⟨rfl,e⟩

theorem codeDescent {r : Num M → Num M → Prop} (a : Seq.Test hM X r)
    (tr : ∀ x y z, r x y → r y z → r x z)
    (b : ∀ i, r (get R (succ i)) (get R i)) :
    Seq.Thin (CodeLe r) R := by
  intro i j l t
  have d : Closed hM X (fun k => below i k → r (get R k) (get R i)) := by
    unfold Closed
    repeat' first | apply a | code_rule
  apply t
  refine d.ambient.ind hM (fun z => (below_zero hM i z).elim) ?_ j l
  intro k ih e
  rcases (below_succ hM i k).mp e with v|v
  · exact tr _ _ _ (b k) (ih v)
  exact v.symm ▸ b k

end Inner

#print axioms Inner.relInDef
#print axioms Inner.codeDescent

end IHMS2.Internal.Chart
