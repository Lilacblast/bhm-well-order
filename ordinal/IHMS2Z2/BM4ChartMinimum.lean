import IHMS2Z2.BM4ChartPoints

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

macro "chart_ord" : tactic => `(tactic|
  repeat' first
    | assumption
    | apply O.const
    | apply O.top
    | apply O.drop
    | apply O.pt
    | apply O.lt
    | apply O.eq
    | apply D.exO
    | apply D.allO
    | apply D.valid
    | apply D.well
    | apply D.lt
    | chart_atom)

def PredO (p : OrdType hM → Prop) :=
  ∀ {B : SortContext sig} {x : Val M B → OrdType hM}, O x → D (fun v => p (x v))

def PredNO (p : Num M → OrdType hM → Prop) :=
  ∀ {B : SortContext sig} {x : Val M B → Num M} {y : Val M B → OrdType hM},
    T x → O y → D (fun v => p (x v) (y v))

theorem O.fixed (A : Code M) {x : Val M B → Num M} (e : T x) :
    O (fun v => point hM A (x v)) :=
  O.pt (T.const A.field) (T.const A.order) e

theorem point_valid {A : Code M} (w : IsWellOrder A) {i : Num M} (e : member i A.field) :
    point hM A i = typeOf hM ⟨A,w,i,e⟩ := point_eq ⟨A,w,i,e⟩

theorem point_lt {A : Code M} (w : IsWellOrder A) {i j : Num M}
    (e : member i A.field) (d : member j A.field) :
    A.lt i j ↔ ol (point hM A i) (point hM A j) := by
  rw [point_valid w e,point_valid w d]
  exact OrdinalTypes.points_compare hM A w e d

theorem point_down {A : Code M} (w : IsWellOrder A) {j : Num M} (d : member j A.field)
    {x : OrdType hM} (l : ol x (point hM A j)) :
    ∃ i, A.lt i j ∧ point hM A i = x := by
  obtain ⟨a,rfl⟩ := labelOf x
  rw [point_valid w d] at l
  obtain ⟨i,h,k⟩ := (OrdinalTypes.type_lt hM).mp l
  exact ⟨i,h,by rw [point_valid w h.1]; exact ((OrdinalTypes.type_eq hM).mpr k).symm⟩

/-- For any definable class, one inhabitant suffices to obtain a least one.
    This only calls minimum on a single coded order of the model. -/
theorem PredO.min {p : OrdType hM → Prop} (d : PredO p) (e : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, ol y x → ¬p y := by
  obtain ⟨x,h⟩ := e
  obtain ⟨a,rfl⟩ := labelOf x
  let A := a.code
  have g : Def (fun n => p (point hM A n)) := d (O.fixed A T.top)
  obtain ⟨X,xh⟩ := g.set hM
  obtain ⟨i,m,k,u⟩ := a.wellOrder.minimum X ⟨a.point,a.inField,(xh _).mpr
    (by rw [show point hM A a.point = typeOf hM a from point_eq a]; exact h)⟩
  refine ⟨_,(xh i).mp k,fun y l v => ?_⟩
  obtain ⟨j,ji,eq⟩ := point_down a.wellOrder m l
  exact u j ji ((xh j).mpr (by rw [eq]; exact v))

theorem PredO.ind {p : OrdType hM → Prop} (d : PredO p)
    (s : ∀ x, (∀ y, ol y x → p y) → p x) : ∀ x, p x := by
  classical
  have nd : PredO (fun x => ¬p x) := fun h => (d h).not
  intro x
  apply Classical.byContradiction
  intro b
  obtain ⟨z,h,l⟩ := nd.min ⟨x,b⟩
  exact h (s _ fun y a => Classical.byContradiction (l y a))

theorem PredNO.range {p : Num M → OrdType hM → Prop} (d : PredNO p) :
    PredO (fun x => ∃ i, p i x) := by
  intro B x a
  apply D.ex
  exact d T.top a.lift

theorem PredO.above {p : OrdType hM → Prop} (d : PredO p) :
    PredO (fun x => ∃ y, ol x y ∧ p y) := by
  intro B x a
  apply D.exO
  apply D.and
  · chart_ord
  · exact d O.top

#print axioms PredO.ind

end IHMS2.Internal.Chart
