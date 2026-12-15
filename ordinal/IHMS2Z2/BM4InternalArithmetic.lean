import IHMS2Z2.BM4InternalBranch
import Z2BM4.NativeCompleteness

/-! Eliminate true first-order arithmetic from the source of a BM4 bound.
    The guard is a single closed arithmetic sentence extracted from a
    finite Hilbert derivation. It is checked on each edge, not introduced
    as a new axiom of the final theory. -/
namespace IHMS2.Internal

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real column member columnAt zero succ)
variable {M : Structure.{0,0,0,0} sig}


open DiagramFormula (numberQuantifiers)
open Item1IntrinsicSevenChallenger (sentence)
open YesMetaZFC.Automation.SyntaxNatCoding


def TrueNumber (φ : Sentence sig) : Prop :=
  numberQuantifiers φ = true ∧ φ.TrueIn fullModel

def Accurate (M : Structure.{0,0,0,0} sig) : Prop :=
  ∀ φ : Sentence sig, TrueNumber φ → φ.TrueIn M

def augmented : Theory sig := fun s => Z2 s ∨ TrueNumber s

private def truths (M : Structure.{0,0,0,0} sig) : Theory sig := fun s => s.TrueIn M

/-- Take the conjunction of just the extra hypotheses used by this proof. -/
theorem finiteUse {F} {φ : OpenFormula sig F} (d : HilbertDerivation augmented F φ) :
    ∃ t : Sentence sig, TrueNumber t ∧ ∀ M : Structure.{0,0,0,0} sig,
      Theory.Models M Z2 → t.TrueIn M → Nonempty (HilbertDerivation (truths M) F φ) := by
  induction d with
  | logical_axiom a => exact ⟨.truth,⟨rfl,True.intro⟩,fun _ _ _ => ⟨.logical_axiom a⟩⟩
  | @theory_axiom _ s a =>
    rcases a with z|t
    · exact ⟨.truth,⟨rfl,True.intro⟩,fun _ hM _ => ⟨.theory_axiom (hM s z)⟩⟩
    · exact ⟨s,t,fun _ _ h => ⟨.theory_axiom h⟩⟩
  | modus_ponens _ _ i j =>
    obtain ⟨s,hs,l⟩ := i
    obtain ⟨t,ht,r⟩ := j
    refine ⟨.conj s t,⟨Bool.and_eq_true_iff.mpr ⟨hs.1,ht.1⟩,hs.2,ht.2⟩,?_⟩
    intro M hM h
    obtain ⟨x⟩ := l M hM h.1
    obtain ⟨y⟩ := r M hM h.2
    exact ⟨.modus_ponens x y⟩
  | forall_generalization _ ih =>
    obtain ⟨t,ht,u⟩ := ih
    exact ⟨t,ht,fun M hM e => (u M hM e).map fun d => .forall_generalization d⟩
  | free_strengthening _ ih =>
    obtain ⟨t,ht,u⟩ := ih
    exact ⟨t,ht,fun M hM e => (u M hM e).map fun d => .free_strengthening d⟩
  | free_substitution ρ _ ih =>
    obtain ⟨t,ht,u⟩ := ih
    exact ⟨t,ht,fun M hM e => (u M hM e).map fun d => .free_substitution ρ d⟩

-- The same finite signature coding as Z2BM4.NativeCompleteness,
-- whose derive specializes the background theory to Z2.
private def symbols : SymbolCoding sig where
  sort := ⟨fun s => match s with | .num => 0 | .set => 1, by intro a b h; cases a <;> cases b <;> simp_all⟩
  function := ⟨fun f => match f with | .zero => 0 | .succ => 1 | .add => 2 | .mul => 3,
    by intro a b h; cases a <;> cases b <;> simp_all⟩
  relation := ⟨fun _ => 0, by intro a b _; cases a; cases b; rfl⟩

theorem finiteGuard {s : Sentence sig}
    (proof : ∀ M : Structure.{0,0,0,0} sig, Theory.Models M Z2 → Accurate M → s.TrueIn M) :
    ∃ t : Sentence sig, TrueNumber t ∧ ∀ M : Structure.{0,0,0,0} sig,
      Theory.Models M Z2 → t.TrueIn M → s.TrueIn M := by
  have all : Theory.SemanticallyEntails.{0,0,0,0} augmented s :=
    fun M h => proof M (fun z a => h z (.inl a)) (fun z a => h z (.inr a))
  obtain ⟨d⟩ := Completeness.strong_completeness (schedule symbols) all
  obtain ⟨t,ht,k⟩ := finiteUse d
  refine ⟨t,ht,?_⟩
  intro M hM u
  obtain ⟨w⟩ := k M hM u
  exact w.sound (M := M) (fun _ e => e) Env.empty

theorem numericRename {B F B' F'} (p : Formula sig B F) (s : Renaming sig B F B' F') :
    numberQuantifiers (p.rename s) = numberQuantifiers p := by
  cases s with
  | id => rfl
  | map b f =>
    change numberQuantifiers (Formula.renameMapped b f p) = _
    induction p generalizing B' F' with
    | truth | falsum | equal | rel => rfl
    | neg _ ih => exact ih _ _
    | imp _ _ l r | conj _ _ l r | disj _ _ l r | iff _ _ l r =>
      exact congr (congrArg Bool.and (l _ _)) (r _ _)
    | forallE s _ ih | existsE s _ ih =>
      cases s with | num => exact ih _ _ | set => rfl

def guard (t : Sentence sig) (p : Binary) : Binary :=
  .conj t.fromSentence p

theorem read_guard (t : Sentence sig) (p : Binary) (x y : Num M) :
    Rel (guard t p) x y ↔ t.TrueIn M ∧ Rel p x y :=
  and_congr (Formula.satisfies_fromSentence _ _) Iff.rfl

theorem numeric_guard {t : Sentence sig} (v : TrueNumber t) {p : Binary}
    (a : numberQuantifiers p = true) : numberQuantifiers (guard t p) = true :=
  Bool.and_eq_true_iff.mpr ⟨(numericRename t _).trans v.1,a⟩

#print axioms finiteGuard
#print axioms numeric_guard

/-- This is a Z2 derivation with no extra theory axioms.  If the guard fails
    in a model, that model sees only the empty relation. -/
theorem guardedMinimum {p : Binary}
    (ok : ∀ M : Structure.{0,0,0,0} sig, Theory.Models M Z2 → Accurate M →
      (sentence p).TrueIn M) :
    ∃ t : Sentence sig, TrueNumber t ∧ ∀ M : Structure.{0,0,0,0} sig, Theory.Models M Z2 → (sentence (guard t p)).TrueIn M := by
  obtain ⟨t,ht,h⟩ := finiteGuard ok
  refine ⟨t,ht,fun M hM => (minimum_iff hM _).mpr ?_⟩
  intro H b
  obtain ⟨x,hx,_⟩ := b.1 (zero M)
  obtain ⟨y,hy,_⟩ := b.1 (succ (zero M))
  have v := ((read_guard t p _ _).mp (b.2 _ _ _ hx hy)).1
  apply (minimum_iff hM _).mp (h M hM v) H
  exact ⟨b.1, fun i u w a c => ((read_guard t p _ _).mp (b.2 _ _ _ a c)).2⟩

end IHMS2.Internal
