import IHMS2Z2.BM4InternalOrbit
import Z2BM4.Source.IntrinsicSevenChallenger
import Z2BM4.Converse.LeastOutput

/-! The object theory's minimum sentence is equivalent to absence of an
    internally coded infinite descent, also over nonstandard number domains. -/
namespace IHMS2.Internal

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real column member columnAt zero succ)
variable {M : Structure.{0,0,0,0} sig}
open Item1IntrinsicSevenChallenger (sentence)

private abbrev fn {B F : SortContext sig} (i : Variable F N) : NT B F := .fvar i
private abbrev fs {B F : SortContext sig} (i : Variable F S) : ST B F := .fvar i
private abbrev bn {B F : SortContext sig} (i : Variable B N) : NT B F := .bvar i
private abbrev inAt {B F : SortContext sig} (x : NT B F) (P : ST B F) : Formula sig B F :=
  .rel () (.cons x (.cons P .nil))

def Branch (p : Binary) (H : Real M) :=
  Sequence H ∧ ∀ i x y, column H i x → column H (succ i) y → Rel p y x

private def candidates (p : Binary) : OpenFormula sig [N,N,S] :=
  .conj (inAt (fn (.there .here)) (fs (.there (.there .here))))
    (at₂ p (fn (.there .here)) (fn .here))

theorem descend (hM : Theory.Models M Z2) (p : Binary) (P : Real M)
    (inh : ∃ a, member a P) (bad : ∀ x, member x P → ∃ y, member y P ∧ Rel p y x) :
    ∃ H : Real M, Branch p H ∧ ∀ i x, column H i x → member x P := by
  obtain ⟨G,g⟩ := FirstGap.graphOfFormula hM (candidates p) ((Env.empty (M := M)).pushFree P)
  have graph (x y) : column G x y ↔ member y P ∧ Rel p y x := by
    apply (g x y).trans
    simp only [candidates,Formula.satisfies,inAt,at₂_read]
    rfl
  obtain ⟨D,d,least⟩ := FirstGap.leastOutputs hM G
  have choice (x y) (hx : member x P) (hxy : column D x y) : member y P ∧ Rel p y x :=
    (graph x y).mp (least x y hxy ((bad x hx).imp fun z => (graph x z).mpr))
  obtain ⟨a,ha⟩ := inh
  obtain ⟨H,o⟩ := orbit hM a D
  have total := o.sequence hM d
  have stays := o.invariant hM ha (fun x y hx dxy => (choice x y hx dxy).1)
  refine ⟨H,⟨total,?_⟩,stays⟩
  intro i x y hx hy
  obtain ⟨z,hz,e⟩ := (o.step i y).mp hy
  obtain rfl := (total i).unique hx hz
  exact (choice _ y (stays _ _ hx) e).2

private def rangeOf : OpenFormula sig [N,S] :=
  .existsE N (columnAt (fs (.there .here)) (bn .here) (fn .here))

theorem rangeSet (hM : Theory.Models M Z2) (H : Real M) :
    ∃ P : Real M, ∀ x, member x P ↔ ∃ i, column H i x := by
  obtain ⟨P,v⟩ := DiagramColumns.comprehension_read rangeOf (hM _ (.comprehension _))
    ((Env.empty (M := M)).pushFree H)
  refine ⟨P,fun x => ?_⟩
  apply (v x).trans
  simp only [rangeOf,Formula.satisfies,DiagramColumns.column_read]
  rfl

theorem minimum_iff (hM : Theory.Models M Z2) (p : Binary) :
    (sentence p).TrueIn M ↔ ∀ H : Real M, ¬ Branch p H := by
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence _ _ M).symm.trans
  apply (Item1CounterexampleSource.satisfies_iff_minimal _ _ M).trans
  change (∀ P : Real M, (∃ x, member x P) →
    ∃ x, member x P ∧ ∀ y, Rel p y x → ¬ member y P) ↔ _
  constructor
  · intro min H b
    obtain ⟨P,s⟩ := rangeSet hM H
    obtain ⟨a,ha,_⟩ := b.1 (zero M)
    obtain ⟨x,hx,least⟩ := min P ⟨a,(s a).mpr ⟨_,ha⟩⟩
    obtain ⟨i,ix⟩ := (s x).mp hx
    obtain ⟨y,iy,_⟩ := b.1 (succ i)
    exact least y (b.2 i x y ix iy) ((s y).mpr ⟨_,iy⟩)
  intro no P inh
  by_contra fail
  have bad (x) (hx : member x P) : ∃ y, member y P ∧ Rel p y x := by
    by_contra f
    exact fail ⟨x,hx, fun y l hy => f ⟨y,hy,l⟩⟩
  obtain ⟨H,b,_⟩ := descend hM p P inh bad
  exact no H b

end IHMS2.Internal
