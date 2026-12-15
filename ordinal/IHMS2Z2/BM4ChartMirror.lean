import IHMS2Z2.BM4ChartLeadingTree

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

def TrueArithmetic (M : Structure.{0,0,0,0} sig) :=
  ∀ φ : Sentence sig, numberQuantifiers φ = true ∧ φ.TrueIn fullModel → φ.TrueIn M

def Law (p : Val fullModel B → Prop) (u : Val M B → Prop) :=
  ∃ φ : Formula sig B [], numberQuantifiers φ = true ∧
    (∀ v, φ.satisfies v ↔ p v) ∧ ∀ v, φ.satisfies v ↔ u v

theorem transfer (h : TrueArithmetic M) {p q : Prop}
    (e : Law (fun _ : Val fullModel [] => p) (fun _ : Val M [] => q)) (t : p) : q := by
  obtain ⟨φ,n,a,b⟩ := e
  exact (b Env.empty).mp (h φ ⟨n,(a Env.empty).mpr t⟩)

theorem Law.congr (h : Law p u) (f : ∀ v, p v ↔ q v) (g : ∀ v, u v ↔ w v) :
    Law q w := by
  obtain ⟨φ,n,a,b⟩ := h
  exact ⟨φ,n,fun i => (a i).trans (f i),fun i => (b i).trans (g i)⟩

theorem Law.neg (h : Law p u) : Law (fun i => ¬ p i) (fun i => ¬u i) := by
  obtain ⟨φ,n,a,b⟩ := h
  exact ⟨.neg φ,n,fun i => not_congr (a i),fun i => not_congr (b i)⟩

theorem Law.and (h : Law p u) (k : Law q w) :
    Law (fun i => p i ∧ q i) (fun i => u i ∧ w i) := by
  obtain ⟨φ,n,a,b⟩ := h
  obtain ⟨ψ,m,c,d⟩ := k
  exact ⟨.conj φ ψ,Bool.and_eq_true_iff.mpr ⟨n,m⟩,fun i => and_congr (a i) (c i),
    fun i => and_congr (b i) (d i)⟩

theorem Law.or (h : Law p u) (k : Law q w) :
    Law (fun i => p i ∨ q i) (fun i => u i ∨ w i) := by
  obtain ⟨φ,n,a,b⟩ := h
  obtain ⟨ψ,m,c,d⟩ := k
  exact ⟨.disj φ ψ,Bool.and_eq_true_iff.mpr ⟨n,m⟩,fun i => or_congr (a i) (c i),
    fun i => or_congr (b i) (d i)⟩

theorem Law.imp (h : Law p u) (k : Law q w) :
    Law (fun i => p i → q i) (fun i => u i → w i) := by
  obtain ⟨φ,n,a,b⟩ := h
  obtain ⟨ψ,m,c,d⟩ := k
  exact ⟨.imp φ ψ,Bool.and_eq_true_iff.mpr ⟨n,m⟩,fun i => imp_congr (a i) (c i),
    fun i => imp_congr (b i) (d i)⟩

theorem Law.iff (h : Law p u) (k : Law q w) :
    Law (fun i => p i ↔ q i) (fun i => u i ↔ w i) := by
  obtain ⟨φ,n,a,b⟩ := h
  obtain ⟨ψ,m,c,d⟩ := k
  exact ⟨.iff φ ψ,Bool.and_eq_true_iff.mpr ⟨n,m⟩,fun i => iff_congr (a i) (c i),
    fun i => iff_congr (b i) (d i)⟩

theorem Law.all {f : Val fullModel B → Nat → Prop} {g : Val M B → Num M → Prop}
    (h : Law (fun v : Val fullModel (N::B) => f (tl v) (hd v))
      (fun v : Val M (N::B) => g (tl v) (hd v))) :
    Law (fun v => ∀ n, f v n) (fun v => ∀ n, g v n) := by
  obtain ⟨φ,n,a,b⟩ := h
  refine ⟨.forallE N φ,n,fun v => forall_congr' fun i => ?_,fun v => forall_congr' fun i => ?_⟩
  · simpa only [tl_push,hd_push] using a (v.pushBound i)
  · simpa only [tl_push,hd_push] using b (v.pushBound i)

theorem Law.ex {f : Val fullModel B → Nat → Prop} {g : Val M B → Num M → Prop}
    (h : Law (fun v : Val fullModel (N::B) => f (tl v) (hd v))
      (fun v : Val M (N::B) => g (tl v) (hd v))) :
    Law (fun v => ∃ n, f v n) (fun v => ∃ n, g v n) := by
  obtain ⟨φ,n,a,b⟩ := h
  refine ⟨.existsE N φ,n,fun v => exists_congr fun i => ?_,fun v => exists_congr fun i => ?_⟩
  · simpa only [tl_push,hd_push] using a (v.pushBound i)
  · simpa only [tl_push,hd_push] using b (v.pushBound i)

def Twin (x : Val fullModel B → Nat) (a : Val M B → Num M) :=
  ∃ t : NT B [], (∀ v, t.eval v = x v) ∧ ∀ v, t.eval v = a v

theorem Twin.bvar (i : Variable B N) :
    Twin (fun v => v.boundVal i) (fun v : Val M B => v.boundVal i) :=
  ⟨.bvar i,fun _ => rfl,fun _ => rfl⟩

theorem Twin.top : Twin (fun v : Val fullModel (N::B) => hd v) (fun v : Val M (N::B) => hd v) :=
  bvar .here

theorem Twin.up (h : Twin x a) :
    Twin (fun v : Val fullModel (N::B) => x (tl v)) (fun v : Val M (N::B) => a (tl v)) := by
  obtain ⟨t,e,r⟩ := h
  refine ⟨t.rename (.map (fun j => .there j) (fun j => j)),fun v => ?_, fun v => ?_⟩
  · rw [Term.eval_rename]
    refine Eq.trans ?_ (e (tl v))
    apply congrArg (fun u => t.eval u)
    exact Env.ext (fun _ => rfl) (fun j => nomatch j)
  · rw [Term.eval_rename]
    refine Eq.trans ?_ (r (tl v))
    apply congrArg (fun u => t.eval u)
    exact Env.ext (fun _ => rfl) (fun j => nomatch j)

theorem Twin.eq (h : Twin x a) (k : Twin y b) :
    Law (fun v => x v = y v) (fun v => a v = b v) := by
  obtain ⟨t,e,r⟩ := h
  obtain ⟨s,f,l⟩ := k
  exact ⟨.equal t s,rfl,fun v => by rw [Formula.satisfies,e,f],
    fun v => by rw [Formula.satisfies,r,l]⟩

theorem Twin.lt (h : Twin x a) (k : Twin y b) :
    Law (fun v => x v < y v) (fun v => below (a v) (b v)) := by
  obtain ⟨t,e,r⟩ := h
  obtain ⟨s,f,l⟩ := k
  refine ⟨DiagramColumns.belowAt t s,rfl,fun v => ?_,fun v => ?_⟩
  · rw [DiagramColumns.below_read,e,f]
    change (∃ n : Nat, x v + (n+1) = y v) ↔ _
    exact ⟨fun ⟨d,_⟩ => by omega,fun g => ⟨y v - x v - 1,by omega⟩⟩
  rw [DiagramColumns.below_read,r,l]

end Mirror
#print axioms Mirror.transfer
#print axioms Mirror.Twin.lt

end IHMS2.Internal.Chart
