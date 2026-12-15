import IHMS2Z2.BM4ChartFunctions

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
variable {i j k l : Val M B → OrdType hM}

namespace OP

noncomputable def fst (a : OrdType hM) := Classical.choose (represent a)
noncomputable def snd (a : OrdType hM) := Classical.choose (Classical.choose_spec (represent a))
theorem parts (a : OrdType hM) : Link (fst a) (snd a) a :=
  Classical.choose_spec (Classical.choose_spec (represent a))
@[simp] theorem rebuild (a : OrdType hM) : pack (fst a) (snd a) = a := link_iff.mp (parts a)
@[simp] theorem first (a b : OrdType hM) : fst (pack a b) = a := ((parts _).inj (link a b)).1
@[simp] theorem second (a b : OrdType hM) : snd (pack a b) = b := ((parts _).inj (link a b)).2

end OP

theorem R.fst (a : R i) : R (fun v => OP.fst (i v)) := by
  intro F p y s c
  have d : PredOOO (@Link _ hM) := link_def
  have e : D (fun v => ∃ z, Link (y v) z (i (p v))) := by
    apply D.exO
    exact d.use (O.graph (c.reindex Shift.start.more.more.more)) O.top.graph
      (a.reindex (Shift.start.more.more.more.chain s))
  apply e.congr
  intro v
  dsimp only
  exact ⟨fun ⟨_,h⟩ => ((parts _).inj h).1, fun e => ⟨_,by rw [←e]; exact parts (i (p v))⟩⟩

theorem R.snd (a : R i) : R (fun v => OP.snd (i v)) := by
  intro F p y s c
  have d : PredOOO (@Link _ hM) := link_def
  have e : D (fun v => ∃ z, Link z (y v) (i (p v))) := by
    apply D.exO
    exact d.use O.top.graph (O.graph (c.reindex Shift.start.more.more.more))
      (a.reindex (Shift.start.more.more.more.chain s))
  apply e.congr
  intro v
  dsimp only
  exact ⟨fun ⟨_,h⟩ => ((parts _).inj h).2, fun e => ⟨_,by rw [←e]; exact parts (i (p v))⟩⟩

macro "chart_expr" : tactic => `(tactic|
  first
    | assumption
    | apply R.pack
    | apply R.fst
    | apply R.snd
    | apply R.drop
    | apply O.graph
    | apply O.nat
    | apply R.lt
    | apply R.eq
    | chart_rule)
macro "chart_eval" : tactic => `(tactic| repeat' chart_expr)

namespace Collapse

variable {P : OrdType hM → Prop} {q : OrdType hM} {C : OrdType hM → OrdType hM → Prop}

theorem unpair (h : Collapse P q C) (p : Paired P) (r : C a b) :
    C (fst a) (fst b) ∧ C (snd a) (snd b) := by
  obtain ⟨s,t⟩ := p.mp (show P (pack (fst a) (snd a)) by rw [rebuild]; exact h.src r)
  obtain ⟨i,u⟩ := h.forward s
  obtain ⟨j,v⟩ := h.forward t
  have w := (h.eq (h.pairing p u v) r).mp (rebuild _)
  rw [←w,first,second]
  exact ⟨u,v⟩

theorem target_pair (h : Collapse P q C) (p : Paired P) (u : ol a q) (v : ol b q) :
    ol (pack a b) q := by
  obtain ⟨_,s⟩ := h.back u
  obtain ⟨_,t⟩ := h.back v
  exact h.tgt (h.pairing p s t)

end Collapse

#print axioms Collapse.unpair

end IHMS2.Internal.Chart
