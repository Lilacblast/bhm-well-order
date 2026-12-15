import IHMS2Z2.BM4ChartPairTable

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

namespace OP

variable {A W : Code M} {i j k : Num M}

theorem addr {k : Val M B → Num M} {x y : Val M B → OrdType hM} (A : Code M)
    (c : T k) (d : O x) (e : O y) :
    D (fun v => Address hM A (k v) (x v) (y v)) := address_def (T.const _) (T.const _) c d e

theorem table (hM : Theory.Models M Z2) (A : Code M) : ∃ W, Table hM A W := by
  have d : Def (fun i => ∃ x y, Address hM A i x y) := by
    unfold Def
    repeat' first | apply addr | chart_rule
  obtain ⟨f,a⟩ := d.set hM
  let R := fun i j => ∃ x y z w, Address hM A i x y ∧ Address hM A j z w ∧ grid x y z w
  have e : Pred₂ R := by
    intro B x y u v
    unfold R
    repeat' first | apply addr | apply grid_def | chart_rule
  obtain ⟨r,b⟩ := e.graph hM
  refine ⟨⟨f,r⟩,a,fun i j x y z w l k => ?_⟩
  constructor
  · rintro ⟨_,_,m⟩
    obtain ⟨_,_,_,_,p,q,t⟩ := (b _ _).mp m
    obtain ⟨rfl,rfl⟩ := l.agree p
    obtain ⟨rfl,rfl⟩ := k.agree q
    exact t
  · exact fun q => ⟨(a _).mpr ⟨_,_,l⟩,(a _).mpr ⟨_,_,k⟩,(b _ _).mpr ⟨_,_,_,_,l,k,q⟩⟩

set_option maxHeartbeats 1200000 in
theorem table_def {f r g d : Val M B → Real M} (a : T f) (b : T r) (c : T g) (e : T d) :
    D (fun v => Table hM ⟨f v,r v⟩ ⟨g v,d v⟩) := by
  unfold Table
  dsimp only
  repeat' first | apply address_def | apply grid_def | chart_rule

def Link (x y z : OrdType hM) :=
  ∃ af ar wf wr i, IsWellOrder ⟨af,ar⟩ ∧ Table hM ⟨af,ar⟩ ⟨wf,wr⟩ ∧
    Address hM ⟨af,ar⟩ i x y ∧ point hM ⟨wf,wr⟩ i = z

theorem link_def {x y z : Val M B → OrdType hM} (a : O x) (b : O y) (c : O z) :
    D (fun v => Link (x v) (y v) (z v)) := by
  unfold Link
  repeat' first | apply table_def | apply address_def | chart_rule

theorem Link.mk (w : IsWellOrder A) (t : Table hM A W) (h : Address hM A i x y) :
    Link x y (point hM W i) := ⟨_,_,_,_,i,w,t,h,rfl⟩

theorem total (x y : OrdType hM) : ∃ z, Link x y z := by
  obtain ⟨u,p,q⟩ := joint x y
  obtain ⟨a,rfl⟩ := labelOf u
  rw [←point_eq a] at p q
  obtain ⟨i,b,rfl⟩ := point_down a.wellOrder a.inField p
  obtain ⟨j,c,rfl⟩ := point_down a.wellOrder a.inField q
  obtain ⟨W,t⟩ := table hM a.code
  exact ⟨_,Link.mk a.wellOrder t ⟨_,_,rfl,b.1,c.1,rfl,rfl⟩⟩

theorem Link.earlier (p : Link x y z) (l : grid a b x y) :
    ∃ u, ol u z ∧ Link a b u := by
  obtain ⟨_,_,_,_,i,w,t,h,rfl⟩ := p
  obtain ⟨j,q⟩ := h.inside w l
  exact ⟨_,(point_lt (t.well w) (t.mem q) (t.mem h)).mp ((t.2 _ _ _ _ _ _ q h).mpr l),.mk w t q⟩

theorem Link.smaller (p : Link x y z) (l : ol u z) :
    ∃ a b, grid a b x y ∧ Link a b u := by
  obtain ⟨_,_,_,_,i,w,t,h,rfl⟩ := p
  obtain ⟨j,k,rfl⟩ := point_down (t.well w) (t.mem h) l
  obtain ⟨a,b,q⟩ := (t.1 _).mp k.1
  exact ⟨a,b,(t.2 _ _ _ _ _ _ q h).mp k,.mk w t q⟩

end OP

end IHMS2.Internal.Chart
