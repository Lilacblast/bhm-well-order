import IHMS2Z2.BM4ChartSets
import Z2BM4.Converse.OrdinalNaming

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

variable {f r g d : Val M B → Real M} {x y : Val M B → Num M}

theorem D.well (a : T f) (b : T r) :
    D (fun v => IsWellOrder ⟨f v,r v⟩) := by
  let A := fun v => Code.mk (f v) (r v)
  have i : D (fun v => ∀ x, ¬ (A v).lt x x) := by
    unfold A Code.lt
    dsimp only
    chart_def
  have t : D (fun v => ∀ x y z, (A v).lt x y → (A v).lt y z → (A v).lt x z) := by
    unfold A Code.lt
    dsimp only
    chart_def
  have c : D (fun v => ∀ x y, member x (f v) → member y (f v) →
      x = y ∨ (A v).lt x y ∨ (A v).lt y x) := by
    unfold A Code.lt
    dsimp only
    chart_def
  apply (i.and (t.and (c.and (D.minimum a b)))).congr
  exact fun v => ⟨fun h => ⟨h.1,fun {x y z} => h.2.1 x y z,h.2.2.1,h.2.2.2⟩,
    fun h => ⟨h.irrefl,fun _ _ _ => h.trans,h.compare,h.minimum⟩⟩

set_option maxHeartbeats 800000 in
theorem D.iso (a : T f) (b : T r) (c : T x) (u : T g) (w : T d) (e : T y) :
    D (fun v => InitialIso ⟨f v,r v⟩ (x v) ⟨g v,d v⟩ (y v)) := by
  unfold InitialIso OrdinalChart.IsoGraph Code.lt
  dsimp only
  chart_def

theorem D.below (a : T f) (b : T r) (c : T x) (u : T g) (w : T d) (e : T y) :
    D (fun v => Below ⟨f v,r v⟩ (x v) ⟨g v,d v⟩ (y v)) := by
  unfold Below
  apply D.ex
  exact (D.lt u.lift w.lift T.top e.lift).and
    (D.iso a.lift b.lift c.lift u.lift w.lift T.top)

def Valid (A : Code M) (i : Num M) := IsWellOrder A ∧ member i A.field

theorem D.valid (a : T f) (b : T r) (c : T x) :
    D (fun v => Valid ⟨f v,r v⟩ (x v)) :=
  (D.well a b).and (c.mem a)

theorem emptyType (hM : Theory.Models M Z2) :
    ∃ t : OrdType hM, ∀ u, ¬ OrdinalTypes.lt hM u t := by
  have a : Def (fun _ : Num M => False) :=
    ⟨[],Assignment.empty,.falsum,fun _ => Iff.rfl⟩
  obtain ⟨f,e⟩ := a.set hM
  have empty (x) : ¬member x f := (e x).mp
  have wo : IsWellOrder ⟨f,f⟩ := by
    refine ⟨fun x h => empty x h.1,?_,fun x _ h => (empty x h).elim,?_⟩
    · exact fun {_ _ _} h => (empty _ h.1).elim
    · rintro _ ⟨x,h,_⟩
      exact (empty x h).elim
  obtain ⟨t,p,_⟩ := OrdinalTypes.wholeOrder hM _ wo
  refine ⟨t,fun u l => ?_⟩
  obtain ⟨j,hj,_⟩ := p.covers u l
  exact empty j hj

noncomputable def bot (hM : Theory.Models M Z2) := Classical.choose (emptyType hM)

theorem notBot {x : OrdType hM} : ¬ OrdinalTypes.lt hM x (bot hM) :=
  Classical.choose_spec (emptyType hM) x

open Classical in
noncomputable def point (hM : Theory.Models M Z2) (A : Code M) (x : Num M) : OrdType hM :=
  if a : Valid A x then typeOf hM ⟨A,a.1,x,a.2⟩ else bot hM

theorem point_eq (l : Label M) : point hM l.code l.point = typeOf hM l :=
  dif_pos (show Valid l.code l.point from ⟨l.wellOrder,l.inField⟩)

theorem labelOf (x : OrdType hM) : ∃ l : Label M, typeOf hM l = x := Quotient.exists_rep x

end IHMS2.Internal.Chart
