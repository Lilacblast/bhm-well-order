import IHMS2Z2.BM4ChartMap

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

namespace Machine
open Ledger
variable {A : Rel hM}

/-- The operations are primitive relation, negation, intersection,
    converse, bounded composition and reading a set by its index. -/
def Body (A E : Rel hM) (t k p q x y : OrdType hM) :=
  (t = tag hM 0 ∧ A p x y) ∨
  (t = tag hM 1 ∧ ¬E p x y) ∨
  (t = tag hM 2 ∧ E p x y ∧ E q x y) ∨
  (t = tag hM 3 ∧ E p y x) ∨
  (t = tag hM 4 ∧ ∃ u, ol u k ∧ E p x u ∧ E q u y) ∨
  (t = tag hM 5 ∧ E x y y)

def Gate (A E : Rel hM) (c t k p q x y : OrdType hM) :=
  (ol x c ∧ ol y c) ∧ ol k c ∧ ol p c ∧ ol q c ∧ Body A E t k p q x y

def Step (A E : Rel hM) (c x y : OrdType hM) :=
  let d := snd (snd c)
  Gate A E c (fst c) (fst d) (fst (snd d)) (snd (snd d)) x y

theorem bodyDef (d : PredOOO A) {L : Val M B → Rel hM} (r : Family L)
    {t k p q x y : Val M B → OrdType hM}
    (f : R t) (g : R k) (s : R p) (u : R q) (a : R x) (b : R y) :
    D (fun v => Body A (L v) (t v) (k v) (p v) (q v) (x v) (y v)) := by
  have j : D (fun v => ∃ z, ol z (k v) ∧ L v (p v) (x v) z ∧ L v (q v) z (y v)) := by
    apply D.exO
    apply D.and
    · chart_eval
    apply D.and
    · apply r Shift.start.more.more.more <;> chart_eval
    · apply r Shift.start.more.more.more <;> chart_eval
  unfold Body
  repeat' first | apply R.eq f | apply j | apply PredOOO.use d | apply r Shift.start | chart_expr

theorem gateDef (d : PredOOO A) {L : Val M B → Rel hM} (r : Family L)
    {c t k p q x y : Val M B → OrdType hM}
    (h : R c) (f : R t) (g : R k) (s : R p) (u : R q) (a : R x) (b : R y) :
    D (fun v => Gate A (L v) (c v) (t v) (k v) (p v) (q v) (x v) (y v)) :=
  ((R.lt a h).and (R.lt b h)).and ((R.lt g h).and ((R.lt s h).and ((R.lt u h).and
    (bodyDef d r f g s u a b))))

theorem gateLocal {k p q t : OrdType hM}
    (e : ∀ i, ol i c → ∀ a b, E i a b ↔ D' i a b) :
    Gate A E c t k p q x y ↔ Gate A D' c t k p q x y := by
  unfold Gate
  by_cases r : ol x c ∧ ol y c
  · by_cases u : ol p c
    · by_cases v : ol q c
      · simp only [Body,e p u,e q v,e x r.1]
      · simp only [v,false_and,and_false]
    · simp only [u,false_and,and_false]
  · exact ⟨fun a => (r a.1).elim,fun a => (r a.1).elim⟩

theorem rule (d : PredOOO A) : Rule (Step A) where
  formula := by
    intro B L x y z e i j k
    unfold Step
    dsimp only
    apply gateDef d e <;> chart_eval
  bound := fun e => e.1
  localEq := fun e => gateLocal e

def Eval (A : Rel hM) := Run (Step A)

theorem evalDef (d : PredOOO A) : PredOOO (Eval A) := Rule.runDef (rule d)

theorem eqn (d : PredOOO A) (c x y : OrdType hM) :
    Eval A c x y ↔ Step A (Eval A) c x y :=
  Rule.equation (rule d) _ _ _

end Machine
#print axioms Machine.evalDef
#print axioms Machine.eqn

end IHMS2.Internal.Chart
