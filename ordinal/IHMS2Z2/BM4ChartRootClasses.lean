import IHMS2Z2.BM4ChartWordOrder

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

open OrdinalChart (Code IsWellOrder InitialIso Below)
open OrdinalTypes (Label OrdType typeOf)
variable {hM : Theory.Models M Z2}

variable {a b c d e f x y z u v w : OrdType hM}

open OP Machine
variable {X : Real M}

namespace Inner

variable {i j k : OrdType hM → OrdType hM} {f g : OrdType hM → Num M}
variable {p r : OrdType hM → Prop}

variable {U V W : OrdType hM → SetOf hM X}

variable {R S T : SetOf hM X}

variable {L : Num M → SetOf hM X → SetOf hM X → Prop}
variable {i' j' n m : Num M}
open DiagramColumns (below_succ below_zero)

variable {A B C D F G Y Z : Obj hM X}
variable {E H : Obj hM X → Obj hM X → Prop}

namespace Scale
variable (D : Scale hM X)

theorem ltDef : Binary D.Lt := by
  intro _ _ _ _
  unfold Lt
  repeat' first | apply D.defn | code_rule

theorem tieDef : Binary D.Tie := by
  intro _ _ _ _
  unfold Tie
  repeat' first | apply D.defn | code_rule

theorem ltTr (e : D.Lt A B) (s : D.Lt B C) : D.Lt A C :=
  fun k => s (D.tr k (D.ltToLe e))

theorem wellLt (w : Whole D.le) : NoFall D.Lt := by
  intro F t
  apply w F (fun _ => trivial)
  intro i
  have d : Closed hM X (fun j => below i j → D.Lt (row F j) (row F i)) := by
    unfold Closed
    repeat' first | apply D.ltDef | code_rule
  apply d.ambient.ind hM (fun l => (below_zero hM _ l).elim)
  intro j ih l
  rcases (below_succ hM _ _).mp l with e|rfl
  · exact D.ltTr (t j) (ih e)
  exact t _

def Least (x y : Obj hM X) := D.Tie x y ∧ ∀ z, D.Tie x z → z = y ∨ Before y z

theorem leastExists (x) : ∃ y, D.Least x y :=
  Query.min (P := D.Tie x) (by intro _ _;apply D.tieDef <;> code_solve)
    ⟨x,D.refl _,D.refl _⟩

noncomputable def rep (x) := Classical.choose (D.leastExists x)

theorem least (x) : D.Least x (D.rep x) := Classical.choose_spec (D.leastExists x)

theorem repIff (x y) : D.rep x = y ↔ D.Least x y := by
  constructor
  · rintro rfl
    exact D.least _
  intro u
  rcases u.2 _ (D.least x).1 with e|e
  · exact e
  rcases (D.least x).2 _ u.1 with f|f
  · exact f.symm
  exact (Before.irrefl _ (e.trans f)).elim

theorem repDef : Action D.rep := by
  intro U s
  apply SetExpr.ofMem
  apply Scheme.congr (p := fun v => ∃ y, D.Least (U (fst v)) y ∧ y.has (number (snd v)))
  · unfold Least
    repeat' first | apply D.tieDef | code_rule
  intro v
  constructor
  · rintro ⟨y,u,e⟩
    rw [(D.repIff ..).mpr u]
    exact e
  exact fun t => ⟨_,D.least _,t⟩

theorem repEq (x y) : D.rep x = D.rep y ↔ D.Tie x y := by
  have h := (D.least x).1
  have k := (D.least y).1
  constructor
  · intro e
    rw [e] at h
    exact ⟨D.tr h.1 k.2,D.tr k.1 h.2⟩
  intro e
  apply (D.repIff ..).mpr
  exact ⟨⟨D.tr e.1 k.1,D.tr k.2 e.2⟩,
    fun z t => (D.least y).2 z ⟨D.tr e.2 t.1,D.tr t.2 e.1⟩⟩

noncomputable def coloring (w : Whole D.le) (f : Obj hM X → Obj hM X)
    (d : Action f) : Coloring hM X where
  tag x := D.rep (f x)
  tagDef := by intro _ _; apply D.repDef;apply d;assumption
  lt := D.Lt
  ltDef := D.ltDef
  wf := D.wellLt w

theorem drops (w : Whole D.le) {f : Obj hM X → Obj hM X} (d : Action f)
    {P : Obj hM X → Prop} (h : ∀ x y, P x → P y → ¬E x y → D.le (f y) (f x)) :
    (D.coloring w f d).Drops E P := by
  intro x y a b e
  have v := h x y a b e
  by_cases u : D.le (f x) (f y)
  · exact .inl ((D.repEq ..).mpr ⟨u,v⟩)
  exact .inr (fun l => u (D.tr (D.least _).1.1 (D.tr l (D.least _).1.2)))

end Scale
end Inner
#print axioms Inner.Scale.repEq
#print axioms Inner.Scale.drops

end IHMS2.Internal.Chart
