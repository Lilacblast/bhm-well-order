import IHMS2Z2.BM4ChartLogic
import Z2BM4.Converse.OrdinalChart

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}


/-- An arbitrary finite weakening of the displayed variables. -/
def Shift (k : Val M B → Val M F) :=
  ∃ i : ∀ {u}, Variable F u → Variable B u,
    ∀ v : Val M B, ∀ {u} (x : Variable F u), v.boundVal (i x) = (k v).boundVal x

theorem Shift.start : Shift (fun v : Val M B => v) :=
  ⟨fun j => j,fun _ _ _ => rfl⟩

theorem Shift.more {k : Val M B → Val M (s :: F)} (a : Shift k) :
    Shift (fun v => tl (k v)) := by
  obtain ⟨i,c⟩ := a
  exact ⟨fun x => i (.there x),fun v _ x => c v (.there x)⟩

theorem T.drop {k : Val M B → Val M (s :: F)} {x : Val M F → M.Carrier t}
    (a : T x) (b : Shift k) : T (fun v => x (tl (k v))) := by
  obtain ⟨_,e,u,h⟩ := a
  obtain ⟨i,c⟩ := b.more
  refine ⟨_,e,u.rename (.map i (fun v => v)),fun v => ?_⟩
  dsimp only
  rw [Term.eval_rename,←h]
  exact congrArg (fun r => u.eval r) (Env.ext (fun x => c v x) (fun _ => rfl))

theorem D.drop {k : Val M B → Val M (s :: F)} {p : Val M F → Prop}
    (a : D p) (b : Shift k) : D (fun v => p (tl (k v))) := by
  obtain ⟨_,e,u,h⟩ := a
  obtain ⟨i,c⟩ := b.more
  refine ⟨_,e,u.rename (.map i (fun v => v)),fun v => ?_⟩
  dsimp only
  rw [Formula.satisfies_rename,←h]
  exact Iff.of_eq (congrArg (fun r => u.satisfies r) (Env.ext (fun x => c v x) (fun _ => rfl)))

/-- Close a definability goal using its displayed connectives and variables. -/
macro "chart_atom" : tactic => `(tactic|
  first
    | assumption
    | apply T.const
    | apply T.top
    | apply Shift.start
    | apply Shift.more
    | apply T.drop
    | apply T.col
    | apply T.mem
    | apply T.lt
    | apply T.eq
    | apply T.pair
    | apply T.succ
    | apply D.and
    | apply D.or
    | apply D.iff
    | apply D.not
    | apply D.imp
    | apply D.ex
    | apply D.all
    | apply D.drop)

macro "chart_def" : tactic => `(tactic| repeat' chart_atom)

open OrdinalChart

def Pred₂ (p : Num M → Num M → Prop) :=
  ∀ {B : SortContext sig} {x y : Val M B → Num M}, T x → T y → D (fun v => p (x v) (y v))

theorem Pred₂.graph {p : Num M → Num M → Prop} (d : Pred₂ p) (hM : Theory.Models M Z2) :
    ∃ G : Real M, ∀ i x, column G i x ↔ p i x := by
  have a : Def (fun k : Num M => ∃ i x, k = pair i x ∧ p i x) := by
    unfold Def
    apply D.ex
    apply D.ex
    apply D.and
    · chart_def
    · exact d T.top.lift T.top
  obtain ⟨G,h⟩ := a.set hM
  refine ⟨G,fun i x => (h (pair i x)).trans ⟨?_,fun q => ⟨_,_,rfl,q⟩⟩⟩
  rintro ⟨u,v,e,hp⟩
  obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM e
  exact hp

theorem D.lt {f r : Val M B → Real M} {x y : Val M B → Num M}
    (a : T f) (b : T r) (c : T x) (d : T y) :
    D (fun v => (Code.mk (f v) (r v)).lt (x v) (y v)) :=
  (c.mem a).and ((d.mem a).and (b.col c d))

theorem D.minimum {f r : Val M B → Real M} (a : T f) (b : T r) :
    D (fun v => Minimum ⟨f v,r v⟩) := by
  unfold Minimum Code.lt
  dsimp only
  chart_def

#print axioms Pred₂.graph

end IHMS2.Internal.Chart
