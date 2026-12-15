import IHMS2Z2.BM4ChartCommonPromotion

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

open DiagramFormula (numberQuantifiers)
namespace Mirror
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}
variable {p q : Val fullModel B → Prop} {u w : Val M B → Prop}

theorem Twin.plus (u : Twin x a) (v : Twin y b) :
    Twin (fun t => x t + y t) (fun t => Chart.plus (a t) (b t)) := by
  obtain ⟨s,k,h⟩ := u
  obtain ⟨r,f,d⟩ := v
  refine ⟨Term.app (σ := sig) Func.add (.cons s (.cons r .nil)),?_,?_⟩
  · intro t;dsimp only;rw [←k t,←f t];rfl
  intro t;dsimp only;rw [←h t,←d t];rfl

theorem Twin.mul (u : Twin x a) (v : Twin y b) :
    Twin (fun t => x t * y t) (fun t => times (a t) (b t)) := by
  obtain ⟨s,k,h⟩ := u
  obtain ⟨r,f,d⟩ := v
  refine ⟨Term.app (σ := sig) Func.mul (.cons s (.cons r .nil)),?_,?_⟩
  · intro t;dsimp only;rw [←k t,←f t];rfl
  intro t;dsimp only;rw [←h t,←d t];rfl

theorem Twin.next (u : Twin x a) : Twin (fun t => x t + 1) (fun t => succ (a t)) := by
  obtain ⟨s,k,h⟩ := u
  refine ⟨Term.app (σ := sig) Func.succ (.cons s .nil),?_,?_⟩
  · intro t;dsimp only;rw [←k t];rfl
  intro t;dsimp only;rw [←h t];rfl

theorem Twin.lit (n : Nat) :
    Twin (fun _ : Val fullModel B => n) (fun _ : Val M B => numeral M n) := by
  induction n with
  | zero => exact ⟨Term.app (σ := sig) Func.zero .nil,fun _ => rfl,fun _ => rfl⟩
  | succ n ih => exact ih.next

theorem Value.plus (d : Value x a) (e : Value y b) :
    Value (fun v => x v + y v) (fun v => Chart.plus (a v) (b v)) := by
  intro C α β i z c l
  exact (d.subst i).two (e.subst i) (r := fun v s t => s + t = z v)
    (s := fun v s t => Chart.plus s t = c v) ((Twin.top.up.plus Twin.top).eq l.up.up)

theorem Value.mul (d : Value x a) (e : Value y b) :
    Value (fun v => x v * y v) (fun v => times (a v) (b v)) := by
  intro C α β i z c l
  exact (d.subst i).two (e.subst i) (r := fun v s t => s * t = z v)
    (s := fun v s t => times s t = c v) ((Twin.top.up.mul Twin.top).eq l.up.up)

macro "numeric_rule" : tactic =>
  `(tactic| first
    | apply Law.neg | apply Value.plus | apply Value.mul
    | apply Twin.lit | apply Twin.plus | apply Twin.mul | apply Twin.next | mirror_rule)

end Mirror

#print axioms Mirror.Value.plus
#print axioms Mirror.Value.mul

end IHMS2.Internal.Chart
