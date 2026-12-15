import IHMS2Z2.BM4HistoryPresentation
import Z2BM4.Converse.OrdinalNaming

/-! Iterate a coded graph along the model's own natural numbers. -/
namespace IHMS2.Internal

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real column member columnAt zero succ)
variable {M : Structure.{0,0,0,0} sig}

private abbrev fn {B F : SortContext sig} (i : Variable F N) : NT B F := .fvar i
private abbrev fs {B F : SortContext sig} (i : Variable F S) : ST B F := .fvar i
private abbrev bn {B F : SortContext sig} (i : Variable B N) : NT B F := .bvar i
private abbrev bs {B F : SortContext sig} (i : Variable B S) : ST B F := .bvar i
private abbrev nilAt {B F : SortContext sig} : NT B F := .app (σ := sig) Func.zero .nil
private abbrev next {B F : SortContext sig} (x : NT B F) : NT B F :=
  .app (σ := sig) Func.succ (.cons x .nil)
private abbrev inAt {B F : SortContext sig} (x : NT B F) (P : ST B F) : Formula sig B F :=
  .rel () (.cons x (.cons P .nil))

/-- The iteration graph as the intersection of all internally closed sets. -/
def Closed (a : Num M) (D H : Real M) :=
  column H (zero M) a ∧ ∀ i x y, column H i x → column D x y → column H (succ i) y

private def intersection : OpenFormula sig [N,N,N,S] :=
  .forallE S <| .imp
    (.conj (columnAt (bs .here) nilAt (fn (.there (.there .here)))) <|
      .forallE N <| .forallE N <| .forallE N <|
        let H := bs (.there (.there (.there .here)))
        let D := fs (.there (.there (.there .here)))
        let i := bn (.there (.there .here))
        let x := bn (.there .here)
        let y := bn .here
        .imp (columnAt H i x) (.imp (columnAt D x y) (columnAt H (next i) y)))
    (columnAt (bs .here) (fn .here) (fn (.there .here)))

theorem leastClosed (hM : Theory.Models M Z2) (a : Num M) (D : Real M) :
    ∃ H, Closed a D H ∧ ∀ K, Closed a D K → ∀ i x, column H i x → column K i x := by
  obtain ⟨H,h⟩ := FirstGap.graphOfFormula hM intersection
    (((Env.empty (M := M)).pushFree D).pushFree a)
  have val (i x) : column H i x ↔ ∀ K, Closed a D K → column K i x := by
    apply (h i x).trans
    simp only [intersection,Formula.satisfies,DiagramColumns.column_read]
    rfl
  exact ⟨H,⟨(val _ _).mpr (fun _ c => c.1), fun i x y u v =>
    (val _ _).mpr fun K c => c.2 _ _ _ ((val _ _).mp u K c) v⟩,
    fun K c _ _ u => (val _ _).mp u K c⟩

private def oneMore : OpenFormula sig [N,N,N,S,S] :=
  .disj (.conj (.equal (fn .here) nilAt) (.equal (fn (.there .here)) (fn (.there (.there .here)))))
    (.existsE N <| .existsE N <|
      let H := fs (.there (.there (.there .here)))
      let D := fs (.there (.there (.there (.there .here))))
      let i := bn (.there .here)
      let x := bn .here
      .conj (.equal (fn .here) (next i))
        (.conj (columnAt H i x) (columnAt D x (fn (.there .here)))))

structure Orbit (a : Num M) (D H : Real M) : Prop where
  base : ∀ y, column H (zero M) y ↔ y = a
  step : ∀ i y, column H (succ i) y ↔ ∃ x, column H i x ∧ column D x y

theorem orbit (hM : Theory.Models M Z2) (a : Num M) (D : Real M) :
    ∃ H, Orbit a D H := by
  obtain ⟨H,c,min⟩ := leastClosed hM a D
  obtain ⟨K,h⟩ := FirstGap.graphOfFormula hM oneMore
    ((((Env.empty (M := M)).pushFree D).pushFree H).pushFree a)
  have val (i y) : column K i y ↔ i = zero M ∧ y = a ∨
      ∃ j x, i = succ j ∧ column H j x ∧ column D x y := by
    apply (h i y).trans
    simp only [oneMore,Formula.satisfies,DiagramColumns.column_read]
    rfl
  have sub (i y) (v : column K i y) : column H i y := by
    rcases (val _ _).mp v with ⟨rfl,rfl⟩|⟨j,x,rfl,w,e⟩
    · exact c.1
    · exact c.2 _ _ _ w e
  have back := min K ⟨(val _ _).mpr (.inl ⟨rfl,rfl⟩),
    fun i x y u v => (val _ _).mpr (.inr ⟨i,x,rfl,sub i x u,v⟩)⟩
  have nz : ∀ i : Num M, succ i ≠ zero M := hM _ .nonzero
  have inj : ∀ i j : Num M, succ i = succ j → i = j := hM _ .injective
  refine ⟨H,⟨fun y => ⟨fun v => ?_,fun e => e.symm ▸ c.1⟩,
    fun i y => ⟨fun v => ?_,fun ⟨_,u,e⟩ => c.2 _ _ _ u e⟩⟩⟩
  · rcases (val _ _).mp (back _ _ v) with ⟨_,e⟩|⟨j,_,bad,_⟩
    · exact e
    · exact (nz j bad.symm).elim
  · rcases (val _ _).mp (back _ _ v) with ⟨bad,_⟩|⟨j,x,eq,u,e⟩
    · exact (nz i bad).elim
    · obtain rfl := inj i j eq
      exact ⟨x,u,e⟩

#print axioms orbit

/-- A number sequence coded by a set inside the model. -/
def Sequence (H : Real M) := ∀ i, ∃! y, column H i y

private def uniqueAt : OpenFormula sig [N,S] :=
  .existsE N <| .conj (columnAt (fs (.there .here)) (fn .here) (bn .here))
    (.forallE N <| .imp (columnAt (fs (.there .here)) (fn .here) (bn .here))
      (.equal (bn .here) (bn (.there .here))))

theorem Orbit.sequence {a : Num M} {D H : Real M}
    (o : Orbit a D H) (hM : Theory.Models M Z2) (d : Sequence D) : Sequence H := by
  refine DiagramColumns.inductionOnFormula hM uniqueAt ((Env.empty (M := M)).pushFree H)
    (fun i => ∃! y, column H i y) ?_ ?_ ?_
  · intro i
    simp only [uniqueAt,Formula.satisfies,DiagramColumns.column_read]
    rfl
  · exact ⟨a,(o.base a).mpr rfl,fun y => (o.base y).mp⟩
  intro i ih
  obtain ⟨x,hx,only⟩ := ih
  obtain ⟨y,hy,unq⟩ := d x
  refine ⟨y,(o.step i y).mpr ⟨x,hx,hy⟩,fun z hz => ?_⟩
  obtain ⟨x',hx',hz'⟩ := (o.step i z).mp hz
  obtain rfl := only _ hx'
  exact unq z hz'

private def staysAt : OpenFormula sig [N,S,S] :=
  .forallE N <| .imp (columnAt (fs (.there .here)) (fn .here) (bn .here))
    (inAt (bn .here) (fs (.there (.there .here))))

theorem Orbit.invariant {a : Num M} {D H : Real M}
    (o : Orbit a D H) (hM : Theory.Models M Z2) {P : Real M} (start : member a P)
    (step : ∀ x y, member x P → column D x y → member y P) :
    ∀ i x, column H i x → member x P := by
  refine DiagramColumns.inductionOnFormula hM staysAt
    (((Env.empty (M := M)).pushFree P).pushFree H)
    (fun i => ∀ x, column H i x → member x P) ?_ ?_ ?_
  · intro i
    simp only [staysAt,Formula.satisfies,DiagramColumns.column_read,inAt]
    rfl
  · intro x hx
    rwa [(o.base x).mp hx]
  intro i ih y hy
  obtain ⟨x,hx,xy⟩ := (o.step i y).mp hy
  exact step x y (ih x hx) xy

#print axioms Orbit.sequence
#print axioms Orbit.invariant
end IHMS2.Internal
