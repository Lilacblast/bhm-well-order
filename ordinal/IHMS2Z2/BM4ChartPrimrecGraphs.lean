import IHMS2Z2.BM4ChartGraphExpressions
import IHMS2Z2.BM4HistoryPresentation

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

open Z2BM4.CertifiedPresentation

open DiagramFormula (numberQuantifiers)
namespace Mirror
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}
variable {p q : Val fullModel B → Prop} {u w : Val M B → Prop}

theorem presentation {φ : CertifiedPresentation.Binary} {r : Nat → Nat → Prop}
    (h : History.Presents φ r) : Rel2 r (CertifiedPresentation.Rel (M := M) φ) := by
  intro B x y a b u v
  obtain ⟨l,e,d⟩ := u
  obtain ⟨k,f,g⟩ := v
  refine ⟨at₂ φ l k,(nq_subst _ _).trans h.1,?_,?_⟩
  · intro t
    rw [at₂_read,e,f]
    exact h.2 _ _
  intro t
  rw [at₂_read,d,g]

def PairTo (i j k : Num M) :=
  (below i j ∧ plus (times j j) i = k) ∨ (¬below i j ∧ plus (plus (times i i) i) j = k)

theorem pairGraph : Rel3 (fun i j k => Nat.pair i j = k) (PairTo (M := M)) := by
  intro B x y z a b c u v w
  obtain ⟨l,e,d⟩ := u
  obtain ⟨k,f,g⟩ := v
  obtain ⟨j,m,n⟩ := w
  refine ⟨Primitive.paired l k j,rfl,?_,?_⟩
  · intro t
    rw [Primitive.paired_read,e,f,m]
  intro t
  change _ ↔ PairTo (a t) (b t) (c t)
  rw [←d,←g,←n]
  simp only [Primitive.paired,Formula.satisfies,DiagramColumns.below_read]
  rfl

theorem unary (t : TrueArithmetic M) {f : Nat → Nat} (h : Primrec f) :
    ∃ g, Unary (M := M) f g := by
  obtain ⟨φ,d⟩ := Primitive.ofPrimrec (Primrec.nat_iff.mp h)
  obtain ⟨g,k,_⟩ := functional1 (f := f) t (presentation (φ := φ) d)
  exact ⟨g,k⟩

theorem binary (t : TrueArithmetic M) {f : Nat → Nat → Nat} (h : Primrec₂ f) :
    ∃ g, BinaryFn (M := M) f g := by
  let p := fun i : Nat => f i.unpair.1 i.unpair.2
  have a : Primrec p := h.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  obtain ⟨u,d⟩ := unary t a
  let R := fun i j k : Num M => ∃ l, PairTo i j l ∧ u l = k
  have w : Rel3 (fun i j k => f i j = k) R := by
    intro B x y z a b c u₁ u₂ u₃
    have l := Law.ex (f := fun v n => Nat.pair (x v) (y v) = n ∧ p n = z v)
      (g := fun v n => PairTo (a v) (b v) n ∧ u n = c v)
      ((pairGraph u₁.up u₂.up Twin.top).and (d Twin.top u₃.up))
    exact l.congr (fun v => by simp [p]) (fun _ => Iff.rfl)
  obtain ⟨g,k,_⟩ := functional2 t w
  exact ⟨g,k⟩

end Mirror
#print axioms Mirror.presentation
#print axioms Mirror.binary

end IHMS2.Internal.Chart
