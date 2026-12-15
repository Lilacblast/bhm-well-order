import IHMS2Z2.BM4ChartPairTransport
import IHMS2Z2.BM4ChartSkolem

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

structure Numbers (hM : Theory.Models M Z2) (A : Code M) : Prop where
  well : IsWellOrder A
  all : ∀ i, member i A.field
  order : ∀ i j, A.lt i j ↔ below i j

theorem numbersExist (hM : Theory.Models M Z2) : ∃ A : Code M, Numbers hM A := by
  have df : Def (fun i : Num M => i = i) := T.top.eq T.top
  obtain ⟨F,f⟩ := df.set hM
  have dr : Pred₂ (fun i j : Num M => below i j) := fun u v => u.lt v
  obtain ⟨R,r⟩ := dr.graph hM
  have s (i : Num M) := (f i).mpr rfl
  have e (i j : Num M) : (Code.mk F R).lt i j ↔ below i j :=
    ⟨fun h => (r i j).mp h.2.2,fun h => ⟨s i,s j,(r i j).mpr h⟩⟩
  refine ⟨⟨F,R⟩,⟨?_,?_,?_,?_⟩,s,e⟩
  · exact fun i l => below_irrefl hM i ((e i i).mp l)
  · exact fun {i j k} a b => (e i k).mpr (below_trans hM ((e i j).mp a) ((e j k).mp b))
  · intro i j _ _
    rw [e,e]
    rcases below_trichotomy hM i j with h|h|h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  · rintro X ⟨i,_,d⟩
    obtain ⟨j,c,u⟩ := FirstGap.leastNumber hM X ⟨i,d⟩
    exact ⟨j,s j,c,fun k l => u k ((e k j).mp l)⟩

noncomputable def numChart (hM : Theory.Models M Z2) := Classical.choose (numbersExist hM)
theorem numSpec (hM : Theory.Models M Z2) : Numbers hM (numChart hM) :=
  Classical.choose_spec (numbersExist hM)

noncomputable def natO (hM : Theory.Models M Z2) (n : Num M) :=
  point hM (numChart hM) n

theorem O.nat {n : Val M B → Num M} (k : T n) : O (fun v => natO hM (n v)) :=
  O.fixed (numChart hM) k

theorem nat_lt {i j : Num M} : ol (natO hM i) (natO hM j) ↔ below i j := by
  have n := numSpec hM
  exact (point_lt n.well (n.all i) (n.all j)).symm.trans (n.order i j)

theorem nat_inj {i j : Num M} (e : natO hM i = natO hM j) : i = j := by
  rcases below_trichotomy hM i j with l|h|l
  · exact False.elim ((nat_lt.mpr l).ne e)
  · exact h
  · exact False.elim ((nat_lt.mpr l).ne e.symm)

theorem nat_down {j : Num M} (l : ol x (natO hM j)) :
    ∃ i, below i j ∧ natO hM i = x := by
  have n := numSpec hM
  obtain ⟨i,u,v⟩ := point_down n.well (n.all j) l
  exact ⟨i,(n.order _ _).mp u,v⟩

theorem nat_bound (hM : Theory.Models M Z2) : ∃ q, ∀ i, ol (natO hM i) q := by
  have n := numSpec hM
  obtain ⟨t,g,e⟩ := OrdinalTypes.wholeOrder hM _ n.well
  refine ⟨t, fun i => ?_⟩
  unfold natO
  rw [point_valid n.well (n.all i),←e]
  exact g.below i (n.all i)

theorem Collapse.natural {P : OrdType hM → Prop} {q C} (h : Collapse P q C)
    (p : ∀ n, P (natO hM n)) (i : Num M) : C (natO hM i) (natO hM i) := by
  have d : PredO (fun a : OrdType hM => ∀ i, a = natO hM i → C a a) := by
    intro B u h'
    have j : PredOO C := h.represented
    repeat' first | apply j | apply O.nat | chart_rule
  refine d.ind ?_ _ i rfl
  rintro a ih n rfl
  obtain ⟨b,y⟩ := h.forward (p n)
  suffices b = natO hM n by exact this ▸ y
  apply ol.eq
  · intro l
    obtain ⟨k,_,rfl⟩ := nat_down l
    exact l.ne ((h.eq (ih _ l k rfl) y).mpr rfl)
  · intro l
    obtain ⟨t,r⟩ := h.back (l.trans (h.tgt y))
    have u := (h.lt r y).mpr l
    obtain ⟨k,_,rfl⟩ := nat_down u
    exact u.ne ((h.eq (ih _ u k rfl) r).mp rfl)

#print axioms Collapse.natural

end IHMS2.Internal.Chart
