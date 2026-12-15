import IHMS2Z2.BM4ChartPairOrder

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

def Address (hM : Theory.Models M Z2) (A : Code M) (i : Num M) (x y : OrdType hM) :=
  ∃ n m, i = pair n m ∧ member n A.field ∧ member m A.field ∧
    point hM A n = x ∧ point hM A m = y

theorem address_def {f r : Val M B → Real M} {k : Val M B → Num M}
    {x y : Val M B → OrdType hM} (a : T f) (b : T r) (c : T k) (d : O x) (e : O y) :
    D (fun v => Address hM ⟨f v,r v⟩ (k v) (x v) (y v)) := by
  unfold Address
  dsimp only
  chart_ord

theorem Address.agree (a : Address hM A i x y) (b : Address hM A i z w) :
    x = z ∧ y = w := by
  obtain ⟨_,_,rfl,_,_,rfl,rfl⟩ := a
  obtain ⟨_,_,h,_,_,rfl,rfl⟩ := b
  obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM h
  exact ⟨rfl,rfl⟩

theorem point_inj (w : IsWellOrder A) (m : member i A.field) (n : member j A.field)
    (h : point hM A i = point hM A j) : i = j := by
  rcases w.compare _ _ m n with k|k|k
  · exact k
  · exact ((point_lt w m n).mp k).ne h |>.elim
  · exact ((point_lt w n m).mp k).ne h.symm |>.elim

theorem Address.unique (a : Address hM A i x y) (b : Address hM A j x y)
    (w : IsWellOrder A) : i = j := by
  obtain ⟨_,_,rfl,m,n,rfl,rfl⟩ := a
  obtain ⟨_,_,rfl,m',n',e,f⟩ := b
  rw [point_inj w m m' e.symm,point_inj w n n' f.symm]

theorem Address.inside (a : Address hM A i x y) (w : IsWellOrder A)
    (l : grid u v x y) : ∃ j, Address hM A j u v := by
  have down (t : OrdType hM) (p : ¬ ol (peak u v) t) :
      ∃ m, member m A.field ∧ point hM A m = t := by
    have q : ¬ ol (peak x y) (peak u v) := by
      rcases l with h|⟨h,_⟩
      · exact h.asymm
      · exact fun k => k.ne h.symm
    have z : ¬ ol (peak x y) t := fun e => q (e.right p)
    obtain ⟨k,e,h⟩ : ∃ k, member k A.field ∧ point hM A k = peak x y := by
      obtain ⟨i,j,_,m,n,rfl,rfl⟩ := a
      rcases peak_cases (point hM A i) (point hM A j) with d|d
      · exact ⟨_,m,d.symm⟩
      · exact ⟨_,n,d.symm⟩
    rw [←h] at z
    rcases ol.tri t (point hM A k) with l|rfl|l
    · obtain ⟨j,c,r⟩ := point_down w e l
      exact ⟨_,c.1,r⟩
    · exact ⟨_,e,rfl⟩
    · exact (z l).elim
  obtain ⟨i,m,rfl⟩ := down _ (left u v)
  obtain ⟨j,n,rfl⟩ := down _ (right _ v)
  exact ⟨_,_,_,rfl,m,n,rfl,rfl⟩

def Table (hM : Theory.Models M Z2) (A W : Code M) :=
  (∀ i, member i W.field ↔ ∃ x y, Address hM A i x y) ∧
  ∀ i j x y z w, Address hM A i x y → Address hM A j z w → (W.lt i j ↔ grid x y z w)

theorem Table.mem (t : Table hM A W) (a : Address hM A i x y) :
    member i W.field := (t.1 _).mpr ⟨_,_,a⟩

theorem Table.well (t : Table hM A W) (a : IsWellOrder A) : IsWellOrder W := by
  constructor
  · intro i e
    obtain ⟨x,y,b⟩ := (t.1 i).mp e.1
    exact grid_irrefl x y ((t.2 _ _ _ _ _ _ b b).mp e)
  · intro i j k l m
    obtain ⟨x,y,b⟩ := (t.1 i).mp l.1
    obtain ⟨z,w,c⟩ := (t.1 j).mp m.1
    obtain ⟨p,q,d⟩ := (t.1 k).mp m.2.1
    exact (t.2 _ _ _ _ _ _ b d).mpr (grid_trans ((t.2 _ _ _ _ _ _ b c).mp l)
      ((t.2 _ _ _ _ _ _ c d).mp m))
  · intro i j m n
    obtain ⟨x,y,b⟩ := (t.1 i).mp m
    obtain ⟨z,w,c⟩ := (t.1 j).mp n
    rcases grid_tri x y z w with ⟨rfl,rfl⟩|l|l
    · exact .inl (b.unique c a)
    · exact .inr (.inl ((t.2 _ _ _ _ _ _ b c).mpr l))
    · exact .inr (.inr ((t.2 _ _ _ _ _ _ c b).mpr l))
  · rintro P ⟨i,m,p⟩
    obtain ⟨x,y,b⟩ := (t.1 i).mp m
    have d : PredOO (fun x y => ∃ j, Address hM A j x y ∧ member j P) := by
      intro B x y u v
      apply D.ex
      exact (address_def (T.const _) (T.const _) T.top u.lift v.lift).and (T.top.mem (T.const _))
    obtain ⟨z,w,⟨j,c,q⟩,least⟩ := grid_min (p := fun x y => ∃ j, Address hM A j x y ∧ member j P) d ⟨x,y,i,b,p⟩
    refine ⟨j,t.mem c,q,fun k l r => ?_⟩
    obtain ⟨u,v,h⟩ := (t.1 _).mp l.1
    exact least _ _ ⟨k,h,r⟩ ((t.2 _ _ _ _ _ _ h c).mp l)

end OP

end IHMS2.Internal.Chart
