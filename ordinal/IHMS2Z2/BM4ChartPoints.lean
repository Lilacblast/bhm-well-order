import IHMS2Z2.BM4ChartOrder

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

abbrev ol {hM : Theory.Models M Z2} := OrdinalTypes.lt hM

/-- A variable ranging over isomorphism types has three coordinates.
    Malformed triples default to the least type. -/
def O (u : Val M B → OrdType hM) :=
  ∃ (f r : Val M B → Real M) (x : Val M B → Num M), T f ∧ T r ∧ T x ∧
    u = fun v => point hM ⟨f v,r v⟩ (x v)

theorem O.const (x : OrdType hM) : O (fun _ : Val M B => x) := by
  obtain ⟨l,rfl⟩ := labelOf x
  exact ⟨_,_,_,T.const l.code.field,T.const l.code.order,T.const l.point,
    funext fun _ => (point_eq _).symm⟩

theorem O.pt {f r : Val M B → Real M} {x : Val M B → Num M} (a : T f) (b : T r) (c : T x) :
    O (fun v => point hM ⟨f v,r v⟩ (x v)) :=
  ⟨_,_,_,a,b,c,rfl⟩

theorem O.drop {k : Val M B → Val M (s :: F)} {x : Val M F → OrdType hM}
    (a : O x) (b : Shift k) : O (fun v => x (tl (k v))) := by
  obtain ⟨_,_,_,f,r,i,rfl⟩ := a
  exact O.pt (f.drop b) (r.drop b) (i.drop b)

theorem O.lift {x : Val M B → OrdType hM} (a : O x) :
    O (fun v : Val M (s :: B) => x (tl v)) := a.drop Shift.start

private theorem ol_iff (A C : Code M) (x y : Num M) :
    ol (point hM A x) (point hM C y) ↔ Valid C y ∧
      ((Valid A x ∧ Below A x C y) ∨ (¬Valid A x ∧ ∃ j, C.lt j y)) := by
  by_cases b : Valid C y
  · rw [show point hM C y = typeOf hM ⟨C,b.1,y,b.2⟩ from dif_pos b]
    by_cases a : Valid A x
    · simp only [point,a,b,true_and,not_true_eq_false,false_and,or_false]
      exact OrdinalTypes.type_lt hM
    · simp only [point,a,b,not_false_eq_true,false_and,true_and,false_or]
      constructor
      · intro h
        obtain ⟨l,e⟩ := labelOf (bot hM)
        rw [← e] at h
        obtain ⟨j,hj,_⟩ := (OrdinalTypes.type_lt hM).mp h
        exact ⟨j,hj⟩
      · rintro ⟨j,hj⟩
        let l := typeOf hM ⟨C,b.1,j,hj.1⟩
        have hj' : ol l (typeOf hM ⟨C,b.1,y,b.2⟩) :=
          (OrdinalTypes.points_compare hM C b.1 hj.1 b.2).mp hj
        rcases OrdinalTypes.trichotomy hM (bot hM) l with k|k|k
        · exact OrdinalTypes.trans hM k hj'
        · exact k.symm ▸ hj'
        · exact (notBot k).elim
  · rw [show point hM C y = bot hM from dif_neg b]
    exact iff_of_false notBot fun h => b h.1

variable {x y : Val M B → OrdType hM}

theorem O.lt (a : O x) (b : O y) : D (fun v => ol (x v) (y v)) := by
  obtain ⟨_,_,_,f,r,i,rfl⟩ := a
  obtain ⟨_,_,_,g,d,j,rfl⟩ := b
  have v := D.valid f r i
  exact ((D.valid g d j).and ((v.and (D.below f r i g d j)).or
    (v.not.and (D.ex (D.lt g.lift d.lift T.top j.lift))))).congr (fun _ => (ol_iff ..).symm)

theorem O.eq (a : O x) (b : O y) : D (fun v => x v = y v) := by
  apply ((a.lt b).not.and (b.lt a).not).congr
  intro v
  constructor
  · intro h
    exact ((OrdinalTypes.trichotomy hM _ _).resolve_left h.1).resolve_right h.2
  · intro e
    rw [e]
    exact ⟨OrdinalTypes.irrefl hM _,OrdinalTypes.irrefl hM _⟩

abbrev Ob (B : SortContext sig) := N :: S :: S :: B

noncomputable def oh (hM : Theory.Models M Z2) (v : Val M (Ob B)) : OrdType hM :=
  point hM ⟨hd (tl v),hd (tl (tl v))⟩ (hd v)

theorem O.top : O (oh hM (B := B)) := O.pt T.top.lift T.top.lift.lift T.top

theorem D.allO {p : Val M B → OrdType hM → Prop}
    (a : D (fun v : Val M (Ob B) => p (tl (tl (tl v))) (oh hM v))) :
    D (fun v => ∀ x, p v x) := by
  have c : D (fun v => ∀ (r f : Real M) (x : Num M), p v (point hM ⟨f,r⟩ x)) :=
    D.all (D.all (D.all a))
  apply c.congr
  exact fun v => ⟨fun b t => by
    obtain ⟨l,rfl⟩ := labelOf t
    rw [← point_eq l]
    exact b _ _ _,fun b _ _ _ => b _⟩

theorem D.exO {p : Val M B → OrdType hM → Prop}
    (a : D (fun v : Val M (Ob B) => p (tl (tl (tl v))) (oh hM v))) :
    D (fun v => ∃ x, p v x) := by
  have c : D (fun v => ∃ (r f : Real M) (x : Num M), p v (point hM ⟨f,r⟩ x)) :=
    D.ex (D.ex (D.ex a))
  apply c.congr
  intro v
  constructor
  · rintro ⟨_,_,_,q⟩
    exact ⟨_,q⟩
  · rintro ⟨t,q⟩
    obtain ⟨l,rfl⟩ := labelOf t
    exact ⟨l.code.order,l.code.field,l.point,by rwa [point_eq]⟩

end IHMS2.Internal.Chart
