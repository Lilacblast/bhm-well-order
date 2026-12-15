import IHMS2Z2.BM4ChartSetMaps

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

/-- The order compares least program indices, never arbitrary witnesses
    that a real has a name. -/
def Before (R S : SetOf hM X) :=
  ∃ i, decode X i = R ∧ ∀ j, decode X j = S → ol i j

theorem Before.irrefl (R : SetOf hM X) : ¬Before R R := by
  rintro ⟨i,e,m⟩
  exact ol.self _ (m i e)

theorem Before.trans (s : Before R S) (t : Before S T) : Before R T := by
  obtain ⟨i,e,m⟩ := s
  obtain ⟨j,f,n⟩ := t
  exact ⟨_,e,fun k g => (m j f).trans (n k g)⟩

theorem Before.ne (s : Before R S) : R ≠ S := fun e => Before.irrefl S (e ▸ s)

theorem SetExpr.before (u : SetExpr X U) (w : SetExpr X V) : Form X (fun v => Before (U v) (V v)) := by
  unfold Before
  apply Scheme.existsO
  apply Scheme.and
  · exact SetExpr.obtainName (SetExpr.pull u (input X).fst) (input X).snd
  apply Scheme.allO
  apply Scheme.imp
  · exact SetExpr.obtainName (SetExpr.pull w (input X).fst.fst) (input X).snd
  inner_form

def Query (p : SetOf hM X → Prop) :=
  ∀ {U : OrdType hM → SetOf hM X}, SetExpr X U → Form X (fun v => p (U v))

theorem Query.ofCodes {P : SetOf hM X → Prop}
    (s : Form X (fun x => P (decode X x))) : Query P := by
  intro U u
  apply Scheme.congr (p := fun v => ∃ i, decode X i = U v ∧ P (decode X i))
  · apply Scheme.existsO
    exact (SetExpr.obtainName (SetExpr.pull u (input X).fst) (input X).snd).and
      (s.pull (input X).snd)
  · intro v
    constructor
    · rintro ⟨_,e,h⟩
      exact e ▸ h
    · intro h
      obtain ⟨i,e⟩ := nameOf (U v)
      exact ⟨i,e,by rw [e];exact h⟩

theorem Query.min {P : SetOf hM X → Prop} (s : Query P) (e : ∃ R, P R) :
    ∃ R, P R ∧ ∀ S, P S → S = R ∨ Before R S := by
  have d := s (SetExpr.decoded (input X))
  obtain ⟨i,h,g⟩ := formExists d (by
    obtain ⟨R,a⟩ := e
    obtain ⟨c,rfl⟩ := nameOf R
    exact ⟨c,a⟩)
  refine ⟨_,h,fun S k => ?_⟩
  by_cases u : S = decode X i
  · exact .inl u
  right
  refine ⟨i,rfl,fun j v => ?_⟩
  rcases ol.tri i j with l|rfl|l
  · exact l
  · exact (u v.symm).elim
  · exact (g j l (by rw [v];exact k)).elim

theorem Before.tri (R S : SetOf hM X) : Before R S ∨ R = S ∨ Before S R := by
  have d : Query (fun Y => Y = R ∨ Y = S) := by
    apply Query.ofCodes
    inner_form
  obtain ⟨Y,h,k⟩ := Query.min (P := fun Y => Y = R ∨ Y = S) d ⟨R,.inl rfl⟩
  rcases h with e|e
  · rw [e] at k
    exact (k S (.inr rfl)).elim (fun u => .inr (.inl u.symm)) .inl
  · rw [e] at k
    exact .inr (k R (.inl rfl))

theorem Query.ind {P : SetOf hM X → Prop} (s : Query P)
    (step : ∀ R, (∀ S, Before S R → P S) → P R) : ∀ R, P R := by
  intro R
  apply Classical.byContradiction
  intro e
  have d : Query (fun X => ¬P X) := fun u => (s u).not
  obtain ⟨U,h,k⟩ := Query.min (P := fun X => ¬P X) d ⟨R,e⟩
  apply h
  apply step
  intro V l
  apply Classical.byContradiction
  intro g
  exact (k V g).elim l.ne fun z => Before.irrefl _ (l.trans z)

end Inner
#print axioms Inner.Query.min
#print axioms Inner.Query.ind

end IHMS2.Internal.Chart
