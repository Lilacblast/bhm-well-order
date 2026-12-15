import Z2BM4.Converse.DiagramPairing

/-! Parametric definability in an arbitrary Henkin model. A predicate has to be
    represented by one object-language formula, uniformly over every valuation
    of its displayed arguments. Its fixed numerical and real parameters may
    be chosen separately in each model. -/
namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

abbrev Val (M : Structure.{0,0,0,0} sig) (B : SortContext sig) := Env M B []

def hd (v : Val M (s :: B)) : M.Carrier s := v.boundVal .here
def tl (v : Val M (s :: B)) : Val M B :=
  ⟨fun i => v.boundVal (.there i), Assignment.empty⟩

@[simp] theorem hd_push (v : Val M B) (x : M.Carrier s) : hd (v.pushBound x) = x := rfl
@[simp] theorem tl_push (v : Val M B) (x : M.Carrier s) : tl (v.pushBound x) = v :=
  Env.ext (fun _ => rfl) (fun i => nomatch i)

def T (x : Val M B → M.Carrier s) :=
  ∃ F : SortContext sig, ∃ e : Assignment M F, ∃ a : Term sig B F s,
    ∀ v : Val M B, a.eval (M := M) ⟨v.boundVal,e⟩ = x v

def D (p : Val M B → Prop) :=
  ∃ F : SortContext sig, ∃ e : Assignment M F, ∃ a : Formula sig B F,
    ∀ v : Val M B, a.satisfies (M := M) ⟨v.boundVal,e⟩ ↔ p v

private def Extend (M : Structure.{0,0,0,0} sig) (F G : SortContext sig)
    (e : Assignment M F) (d : Assignment M G) :=
  ∃ i : ∀ {u}, Variable F u → Variable G u, ∀ {u} (x : Variable F u), d (i x) = e x

private theorem join (e : Assignment M F) (d : Assignment M G) :
    ∃ w : Assignment M (F ++ G), Extend M F _ e w ∧ Extend M G _ d w := by
  induction F with
  | nil => exact ⟨d, ⟨(fun i => nomatch i), (fun i => nomatch i)⟩, ⟨fun i => i,fun _ => rfl⟩⟩
  | cons a F ih =>
    obtain ⟨w,⟨j,h⟩,⟨k,l⟩⟩ := ih (fun x => e (.there x))
    refine ⟨Assignment.push (e .here) w, ⟨fun x => match x with
      | .here => .here
      | .there v => .there (j v), ?_⟩, ⟨fun x => .there (k x), fun x => l x⟩⟩
    intro _ x
    cases x with
    | here => rfl
    | there v => exact h v

private theorem extendT {x : Val M B → M.Carrier s} {e : Assignment M F}
    {d : Assignment M G} (a : Term sig B F s)
    (h : ∀ v : Val M B, a.eval (M := M) ⟨v.boundVal,e⟩ = x v) (u : Extend M F G e d) :
    ∃ b : Term sig B G s, ∀ v : Val M B, b.eval (M := M) ⟨v.boundVal,d⟩ = x v := by
  obtain ⟨i,c⟩ := u
  refine ⟨a.rename (.map (fun x => x) i),fun v => ?_⟩
  rw [Term.eval_rename, ← h v]
  exact congrArg (fun r => a.eval r) (Env.ext (fun _ => rfl) (fun x => c x))

private theorem extendD {p : Val M B → Prop} {e : Assignment M F}
    {d : Assignment M G} (a : Formula sig B F)
    (h : ∀ v : Val M B, a.satisfies (M := M) ⟨v.boundVal,e⟩ ↔ p v) (u : Extend M F G e d) :
    ∃ b : Formula sig B G, ∀ v : Val M B, b.satisfies (M := M) ⟨v.boundVal,d⟩ ↔ p v := by
  obtain ⟨i,c⟩ := u
  refine ⟨a.rename (.map (fun x => x) i),fun v => ?_⟩
  rw [Formula.satisfies_rename, ← h v]
  exact Iff.of_eq (congrArg (fun r => a.satisfies r) (Env.ext (fun _ => rfl) (fun x => c x)))

theorem T.two {x : Val M B → M.Carrier s} {y : Val M B → M.Carrier t}
    (a : T x) (b : T y) :
    ∃ F : SortContext sig, ∃ e : Assignment M F, ∃ u : Term sig B F s, ∃ w : Term sig B F t,
      (∀ v : Val M B, u.eval (M := M) ⟨v.boundVal,e⟩ = x v) ∧
      (∀ v : Val M B, w.eval (M := M) ⟨v.boundVal,e⟩ = y v) := by
  obtain ⟨_,e,k,l⟩ := a
  obtain ⟨_,d,i,j⟩ := b
  obtain ⟨w,g,h⟩ := join e d
  obtain ⟨q,z⟩ := extendT k l g
  obtain ⟨r,u⟩ := extendT i j h
  exact ⟨_,w,q,r,z,u⟩

theorem D.two {p q : Val M B → Prop} (a : D p) (b : D q) :
    ∃ F : SortContext sig, ∃ e : Assignment M F, ∃ u w : Formula sig B F,
      (∀ v : Val M B, u.satisfies (M := M) ⟨v.boundVal,e⟩ ↔ p v) ∧
      (∀ v : Val M B, w.satisfies (M := M) ⟨v.boundVal,e⟩ ↔ q v) := by
  obtain ⟨_,e,k,l⟩ := a
  obtain ⟨_,d,i,j⟩ := b
  obtain ⟨w,g,h⟩ := join e d
  obtain ⟨q,z⟩ := extendD k l g
  obtain ⟨r,u⟩ := extendD i j h
  exact ⟨_,w,q,r,z,u⟩

theorem T.const (x : M.Carrier s) : T (fun _ : Val M B => x) :=
  ⟨[s], Assignment.push x Assignment.empty, .fvar .here, fun _ => rfl⟩

theorem T.top : T (fun v : Val M (s :: B) => hd v) :=
  ⟨[], Assignment.empty, .bvar .here, fun _ => rfl⟩

theorem T.lift {x : Val M B → M.Carrier s} (a : T x) :
    T (fun v : Val M (t :: B) => x (tl v)) := by
  obtain ⟨_,e,u,h⟩ := a
  refine ⟨_,e,u.rename (.map (fun k => .there k) (fun k => k)),fun v => ?_⟩
  rw [Term.eval_rename]
  exact h (tl v)

theorem D.lift {p : Val M B → Prop} (a : D p) : D (fun v : Val M (s :: B) => p (tl v)) := by
  obtain ⟨_,e,u,h⟩ := a
  refine ⟨_,e,u.rename (.map (fun k => .there k) (fun k => k)),fun v => ?_⟩
  rw [Formula.satisfies_rename]
  exact h (tl v)

end IHMS2.Internal.Chart
