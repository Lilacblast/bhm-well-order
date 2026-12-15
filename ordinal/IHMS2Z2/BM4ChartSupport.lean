import IHMS2Z2.BM4ChartCollapse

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

macro "chart_rule" : tactic => `(tactic|
  first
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

def Written (hM : Theory.Models M Z2) (f r g : Real M) (n : Num M) (x : OrdType hM) :=
  ∃ i, member i f ∧ column g n i ∧ point hM ⟨f,r⟩ i = x

theorem D.written {f r g : Val M B → Real M} {n : Val M B → Num M} {x : Val M B → OrdType hM}
    (u : T f) (v : T r) (w : T g) (k : T n) (a : O x) :
    D (fun b => Written hM (f b) (r b) (g b) (n b) (x b)) := by
  unfold Written
  chart_ord

theorem writtenSpec (f r g : Real M) : PredNO (Written hM f r g) :=
  fun u v => D.written (T.const _) (T.const _) (T.const _) u v

/-- The whole model-definable binary relation, with ordinal outputs below a
    fixed type, fits on one chart. No choice of a representative for each
    of its values is used. -/
theorem PredNO.write {p : Num M → OrdType hM → Prop} (d : PredNO p) (t : OrdType hM) :
    ∃ f r g, ∀ i x, Written hM f r g i x ↔ p i x ∧ ol x t := by
  obtain ⟨l,rfl⟩ := labelOf t
  let A := l.code
  have b : Pred₂ (fun i j => p i (point hM A j) ∧ A.lt j l.point) := by
    intro B i j hi hj
    exact (d hi (O.fixed A hj)).and (D.lt (T.const _) (T.const _) hj (T.const _))
  obtain ⟨G,g⟩ := b.graph hM
  refine ⟨A.field,A.order,G,fun i x => ?_⟩
  rw [←point_eq l]
  constructor
  · rintro ⟨j,h,u,rfl⟩
    obtain ⟨p',q⟩ := (g i j).mp u
    exact ⟨p',(point_lt l.wellOrder h l.inField).mp q⟩
  · rintro ⟨u,k⟩
    obtain ⟨j,h,rfl⟩ := point_down l.wellOrder l.inField k
    exact ⟨j,h.1,(g _ _).mpr ⟨u,h⟩,rfl⟩

theorem larger (x : OrdType hM) : ∃ t, ol x t := by
  obtain ⟨a,rfl⟩ := labelOf x
  obtain ⟨t,g,e⟩ := OrdinalTypes.wholeOrder hM _ a.wellOrder
  exact ⟨t,(e a.point a.inField) ▸ g.below a.point a.inField⟩

theorem joint (x y : OrdType hM) : ∃ t, ol x t ∧ ol y t := by
  rcases OrdinalTypes.trichotomy hM x y with l|rfl|l
  · obtain ⟨t,b⟩ := larger y
    exact ⟨t,OrdinalTypes.trans hM l b,b⟩
  · obtain ⟨t,b⟩ := larger x
    exact ⟨t,b,b⟩
  · obtain ⟨t,b⟩ := larger x
    exact ⟨t,b,OrdinalTypes.trans hM l b⟩

def PredNOOO (p : Num M → OrdType hM → OrdType hM → OrdType hM → Prop) :=
  ∀ {B : SortContext sig} {i : Val M B → Num M} {x y z : Val M B → OrdType hM},
    T i → O x → O y → O z → D (fun b => p (i b) (x b) (y b) (z b))

#print axioms PredNO.write

end IHMS2.Internal.Chart
