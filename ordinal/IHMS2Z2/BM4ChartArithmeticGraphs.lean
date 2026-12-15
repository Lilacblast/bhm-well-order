import IHMS2Z2.BM4ChartEvaluatedTerms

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

def Rel2 (r : Nat → Nat → Prop) (s : Num M → Num M → Prop) :=
  ∀ ⦃B : SortContext sig⦄ ⦃x y : Val fullModel B → Nat⦄ ⦃a b : Val M B → Num M⦄,
    Twin x a → Twin y b → Law (fun v => r (x v) (y v)) (fun v => s (a v) (b v))

def Rel3 (r : Nat → Nat → Nat → Prop) (s : Num M → Num M → Num M → Prop) :=
  ∀ ⦃B : SortContext sig⦄ ⦃x y z : Val fullModel B → Nat⦄ ⦃a b c : Val M B → Num M⦄,
    Twin x a → Twin y b → Twin z c →
    Law (fun v => r (x v) (y v) (z v)) (fun v => s (a v) (b v) (c v))

def Unary (f : Nat → Nat) (g : Num M → Num M) :=
  Rel2 (fun i j => f i = j) (fun i j => g i = j)

def BinaryFn (f : Nat → Nat → Nat) (g : Num M → Num M → Num M) :=
  Rel3 (fun i j k => f i j = k) (fun i j k => g i j = k)

theorem Rel2.app {r : Nat → Nat → Prop} {s : Num M → Num M → Prop}
    (d : Rel2 r s) (h : Value x a) (k : Value y b) :
    Law (fun v => r (x v) (y v)) (fun v => s (a v) (b v)) :=
  h.two k (r := fun _ => r) (s := fun _ => s) (d Twin.top.up Twin.top)

theorem Unary.app {f : Nat → Nat} {g : Num M → Num M}
    (d : Unary f g) (h : Value x a) :
    Value (fun v => f (x v)) (fun v => g (a v)) := by
  intro C α β i y b k
  exact (h.subst i).bind (r := fun v t => f t = y v) (s := fun v t => g t = b v)
    (d Twin.top k.up)

theorem BinaryFn.app {f : Nat → Nat → Nat} {g : Num M → Num M → Num M}
    (d : BinaryFn f g) (h : Value x a) (k : Value y b) :
    Value (fun v => f (x v) (y v)) (fun v => g (a v) (b v)) := by
  intro C α β i z c l
  exact (h.subst i).two (k.subst i) (r := fun v s t => f s t = z v)
    (s := fun v s t => g s t = c v) (d Twin.top.up Twin.top l.up.up)

macro "mirror_rule" : tactic =>
  `(tactic| first
    | apply Law.iff | apply Law.imp | apply Law.neg | apply Law.all | apply Law.ex
    | apply Law.and | apply Law.or | apply Value.eq | apply Value.lt
    | apply Twin.top | exact Twin.top.up | exact Twin.top.up.up | exact Twin.top.up.up.up
    | exact Twin.top.up.up.up.up | exact Twin.top.up.up.up.up.up
    | apply Value.top | apply Twin.value | apply Twin.up | assumption)

theorem functional1 (t : TrueArithmetic M) {f : Nat → Nat} {s : Num M → Num M → Prop}
    (d : Rel2 (fun i j => f i = j) s) : ∃ g, Unary f (M := M) g ∧ ∀ i j, s i j ↔ g i = j := by
  have w : ∀ i, ∃ j, s i j ∧ ∀ k, s i k → j = k := by
    apply transfer (p := ∀ i, ∃ j, f i = j ∧ ∀ k, f i = k → j = k) t
    · repeat' first | apply d | mirror_rule
    exact fun i => ⟨f i,rfl,fun _ h => h⟩
  let g := fun i => (w i).choose
  have e : ∀ i j, s i j ↔ g i = j := fun i j =>
    ⟨(w i).choose_spec.2 j, fun h => h ▸ (w i).choose_spec.1⟩
  refine ⟨g,?_,e⟩
  intro B x y a b l k
  exact (d l k).congr (fun _ => Iff.rfl) (fun v => e _ _)

theorem functional2 (t : TrueArithmetic M) {f : Nat → Nat → Nat}
    {s : Num M → Num M → Num M → Prop} (d : Rel3 (fun i j k => f i j = k) s) :
    ∃ g, BinaryFn f (M := M) g ∧ ∀ i j k, s i j k ↔ g i j = k := by
  have w : ∀ i j, ∃ k, s i j k ∧ ∀ l, s i j l → k = l := by
    apply transfer (p := ∀ i j, ∃ k, f i j = k ∧ ∀ l, f i j = l → k = l) t
    · repeat' first | apply d | mirror_rule
    exact fun i j => ⟨f i j,rfl,fun _ h => h⟩
  let g := fun i j => (w i j).choose
  have e : ∀ i j k, s i j k ↔ g i j = k := fun i j k =>
    ⟨(w i j).choose_spec.2 k, fun h => h ▸ (w i j).choose_spec.1⟩
  refine ⟨g,?_,e⟩
  intro B x y z a b c l k r
  exact (d l k r).congr (fun _ => Iff.rfl) (fun v => e _ _ _)

end Mirror
#print axioms Mirror.functional1
#print axioms Mirror.functional2

end IHMS2.Internal.Chart
