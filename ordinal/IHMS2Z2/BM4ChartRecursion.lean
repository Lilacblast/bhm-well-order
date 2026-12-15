import IHMS2Z2.BM4ChartLedger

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

open OP
variable {E D' : OrdType hM → OrdType hM → OrdType hM → Prop}

abbrev Rel (hM : Theory.Models M Z2) := OrdType hM → OrdType hM → OrdType hM → Prop
namespace Ledger
variable {J : Rel hM → Rel hM}

structure Rule (J : Rel hM → Rel hM) : Prop where
  formula : ∀ {B : SortContext sig} {T : Val M B → Rel hM} {x y z : Val M B → OrdType hM},
    Family T → R x → R y → R z → D (fun v => J (T v) (x v) (y v) (z v))
  bound : ∀ {E x y z}, J E x y z → ol y x ∧ ol z x
  localEq : ∀ {E F x y z}, (∀ t, ol t x → ∀ a b, E t a b ↔ F t a b) →
    (J E x y z ↔ J F x y z)

def Good (J : Rel hM → Rel hM) (t : OrdType hM) (E : Rel hM) :=
  ∀ x, ¬ol t x → ∀ y z, E x y z ↔ J E x y z

def Run (J : Rel hM → Rel hM) (x y z : OrdType hM) :=
  ∃ f r g, Good J x (Read hM f r g) ∧ Read hM f r g x y z

theorem Rule.effect (h : Rule J) (d : PredOOO E) : PredOOO (J E) := by
  intro B x y z a b c
  exact h.formula (Family.fixed (B := B) d) a.graph b.graph c.graph

theorem readUnder {f r g : Val M B → Real M} {x y z : Val M B → OrdType hM}
    (a : T f) (b : T r) (c : T g) (i : R x) (j : R y) (k : R z) :
    D (fun v => Read hM (f v) (r v) (g v) (x v) (y v) (z v)) :=
  Family.ledger a b c Shift.start i j k

theorem Rule.goodDef (h : Rule J) {f r g : Val M B → Real M} {x : Val M B → OrdType hM}
    (a : T f) (b : T r) (c : T g) (i : R x) :
    D (fun v => Good J (x v) (Read hM (f v) (r v) (g v))) := by
  unfold Good
  apply D.allO
  apply D.imp
  · chart_eval
  apply D.allO
  apply D.allO
  apply D.iff
  · apply readUnder <;> chart_eval
  · apply h.formula
    · apply Family.ledger <;> chart_eval
    all_goals chart_eval

theorem Rule.runDef (h : Rule J) : PredOOO (Run J) := by
  intro B x y z a b c
  unfold Run
  repeat' first | apply h.goodDef | apply readUnder | chart_expr

def ExistsAt (J : Rel hM → Rel hM) (t : OrdType hM) :=
  ∃ f r g, Good J t (Read hM f r g)

theorem Rule.existsDef (h : Rule J) : PredO (ExistsAt J) := by
  intro B x a
  unfold ExistsAt
  repeat' first | apply h.goodDef | chart_expr

theorem agree (h : Rule J) (e : PredOOO E) (d : PredOOO D')
    (k : Good J a E) (l : Good J b D') :
    ∀ t, ¬ol a t → ¬ol b t → ∀ y z, E t y z ↔ D' t y z := by
  have c : PredO (fun t => ¬ol a t → ¬ol b t → ∀ y z, E t y z ↔ D' t y z) := by
    intro B t g
    repeat' first | apply e | apply d | chart_rule
  apply c.ind
  intro t ih x y u v
  rw [k t x,l t y]
  exact h.localEq (fun r s => ih r s (fun i => x (i.trans s)) (fun i => y (i.trans s)))

theorem read_agree (h : Rule J) {f r t : Real M} (k : Good J a (Read hM f r t))
    (s : ¬ol a x) (y z : OrdType hM) : Read hM f r t x y z ↔ Run J x y z := by
  constructor
  · intro g
    exact ⟨f,r,t,fun i n => k i (fun l => s (l.right n)),g⟩
  · rintro ⟨f',r',t',m,g⟩
    exact (agree h (readDef f r t) (readDef f' r' t') k m _ s (ol.self _) _ _).mpr g

end Ledger
#print axioms Ledger.agree

end IHMS2.Internal.Chart
