import IHMS2Z2.BM4ChartPredicate

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

variable {p q : Val M B → Prop} {x y : Val M B → Num M} {Z : Val M B → Real M}

theorem D.congr (a : D p) (b : ∀ v, p v ↔ q v) : D q :=
  (funext fun v => propext (b v)) ▸ a

theorem D.not (a : D p) : D (fun v => ¬ p v) := by
  obtain ⟨_,e,k,l⟩ := a
  exact ⟨_,e,.neg k,fun v => not_congr (l v)⟩

theorem D.and (a : D p) (b : D q) : D (fun v => p v ∧ q v) := by
  obtain ⟨_,e,k,l,c,d⟩ := a.two b
  exact ⟨_,e,.conj k l,fun v => and_congr (c v) (d v)⟩

theorem D.or (a : D p) (b : D q) : D (fun v => p v ∨ q v) := by
  obtain ⟨_,e,k,l,c,d⟩ := a.two b
  exact ⟨_,e,.disj k l,fun v => or_congr (c v) (d v)⟩

theorem D.imp (a : D p) (b : D q) : D (fun v => p v → q v) := by
  obtain ⟨_,e,k,l,c,d⟩ := a.two b
  exact ⟨_,e,.imp k l,fun v => imp_congr (c v) (d v)⟩

theorem D.iff (a : D p) (b : D q) : D (fun v => p v ↔ q v) := by
  obtain ⟨_,e,k,l,c,d⟩ := a.two b
  exact ⟨_,e,.iff k l,fun v => iff_congr (c v) (d v)⟩

theorem D.all {f : Val M B → M.Carrier s → Prop}
    (a : D (fun v : Val M (s :: B) => f (tl v) (hd v))) :
    D (fun v => ∀ i, f v i) := by
  obtain ⟨_,e,k,l⟩ := a
  refine ⟨_,e,.forallE s k, fun v => forall_congr' fun i => ?_⟩
  have e' := l (v.pushBound i)
  simp only [hd_push,tl_push] at e'
  exact e'

theorem D.ex {f : Val M B → M.Carrier s → Prop}
    (a : D (fun v : Val M (s :: B) => f (tl v) (hd v))) :
    D (fun v => ∃ i, f v i) := by
  obtain ⟨_,e,k,l⟩ := a
  refine ⟨_,e,.existsE s k, fun v => exists_congr fun i => ?_⟩
  have e' := l (v.pushBound i)
  simp only [hd_push,tl_push] at e'
  exact e'

theorem T.eq {u w : Val M B → M.Carrier s} (a : T u) (b : T w) :
    D (fun v => u v = w v) := by
  obtain ⟨_,e,k,l,c,d⟩ := a.two b
  refine ⟨_,e,.equal k l,fun v => ?_⟩
  rw [Formula.satisfies,c v,d v]

theorem T.mem (a : T x) (b : T Z) : D (fun v => member (x v) (Z v)) := by
  obtain ⟨_,e,k,l,c,d⟩ := a.two b
  refine ⟨_,e,.rel () (.cons k (.cons l .nil)),fun v => ?_⟩
  dsimp only
  rw [← c v,← d v]
  rfl

theorem T.pair (a : T x) (b : T y) : T (fun v => pair (x v) (y v)) := by
  obtain ⟨_,e,k,l,c,d⟩ := a.two b
  refine ⟨_,e,DiagramColumns.pairAt k l,fun v => ?_⟩
  dsimp only
  rw [← c v,← d v]
  rfl

theorem T.lt (a : T x) (b : T y) : D (fun v => below (x v) (y v)) := by
  obtain ⟨_,e,k,l,c,d⟩ := a.two b
  refine ⟨_,e,DiagramColumns.belowAt k l,fun v => ?_⟩
  rw [DiagramColumns.below_read,c v,d v]

theorem T.succ (a : T x) : T (fun v => succ (x v)) := by
  obtain ⟨_,e,k,l⟩ := a
  refine ⟨_,e,Term.app (σ := sig) Func.succ (.cons k .nil),fun v => ?_⟩
  dsimp only
  rw [← l v]
  rfl

theorem T.col (a : T Z) (b : T x) (c : T y) : D (fun v => column (Z v) (x v) (y v)) :=
  (b.pair c).mem a

def Def (P : Num M → Prop) := D (fun v : Val M [N] => P (hd v))

theorem Def.openAt {P : Num M → Prop} (a : Def P) :
    ∃ F, ∃ e : Env M [] F, ∃ φ : OpenFormula sig (N :: F),
      ∀ x, φ.satisfies (e.pushFree x) ↔ P x := by
  obtain ⟨F,e,φ,h⟩ := a
  let ρ : Substitution sig [N] F [] (N :: F) := .map
    (fun x => match x with | .here => .fvar .here | .there i => nomatch i)
    (fun x => .fvar (.there x))
  refine ⟨F,⟨Assignment.empty,e⟩,φ.substitute ρ, fun x => ?_⟩
  rw [Formula.satisfies_substitute]
  apply Iff.trans _ (h (Env.empty.pushBound x))
  apply Iff.of_eq
  apply congrArg (fun r => φ.satisfies r)
  apply Env.ext
  · intro _ v
    cases v with
    | here => rfl
    | there i => cases i
  · intro _ i; rfl

theorem Def.set {P : Num M → Prop} (a : Def P) (hM : Theory.Models M Z2) :
    ∃ X : Real M, ∀ x, member x X ↔ P x := by
  obtain ⟨_,e,φ,f⟩ := a.openAt
  obtain ⟨X,c⟩ := DiagramColumns.comprehension_read φ (hM _ (.comprehension φ)) e
  exact ⟨X,fun x => (c x).trans (f x)⟩

theorem Def.ind {P : Num M → Prop} (a : Def P) (hM : Theory.Models M Z2)
    (z : P (zero M)) (s : ∀ n, P n → P (succ n)) : ∀ n, P n := by
  obtain ⟨_,e,φ,f⟩ := a.openAt
  exact DiagramColumns.inductionOnFormula hM φ e _ f z s

#print axioms Def.set
#print axioms Def.ind

end IHMS2.Internal.Chart
