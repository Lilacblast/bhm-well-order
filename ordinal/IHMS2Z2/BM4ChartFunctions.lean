import IHMS2Z2.BM4ChartNumbers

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

open OP
variable {i j k l : Val M B → OrdType hM}

theorem Shift.chain {p : Val M B → Val M F} {q : Val M F → Val M G}
    (a : Shift p) (b : Shift q) : Shift (fun v => q (p v)) := by
  obtain ⟨i,c⟩ := a
  obtain ⟨j,d⟩ := b
  exact ⟨fun x => i (j x),fun v _ x => (c v _).trans (d (p v) x)⟩

theorem O.reindex {p : Val M B → Val M F} {x : Val M F → OrdType hM} (a : O x)
    (b : Shift p) : O (fun v => x (p v)) := by
  obtain ⟨f,r,n,u,v,w,d⟩ := a
  have re : ∀ {s} {z : Val M F → M.Carrier s}, T z → T (fun v => z (p v)) := by
    rintro _ _ ⟨_,e,k,l⟩
    obtain ⟨j,c⟩ := b
    refine ⟨_,e,k.rename (.map j (fun v => v)),fun v => ?_⟩
    dsimp only
    rw [Term.eval_rename,←l]
    exact congrArg (fun r => k.eval r) (Env.ext (fun x => c v x) (fun _ => rfl))
  exact ⟨_,_,_,re u,re v,re w,funext fun v => congrFun d (p v)⟩

/-- Functions with a definable graph. They need not choose representative
    labels in a way internal to the model. -/
def R (i : Val M B → OrdType hM) :=
  ∀ {F : SortContext sig} {p : Val M F → Val M B} {y : Val M F → OrdType hM},
    Shift p → O y → D (fun v => i (p v) = y v)

theorem O.graph (a : O i) : R i := fun r c => (a.reindex r).eq c

theorem R.drop {p : Val M F → Val M (s :: B)} (a : R i) (b : Shift p) :
    R (fun v => i (tl (p v))) := fun d => a (d.chain b.more)

theorem R.lift (a : R i) : R (fun v : Val M (s :: B) => i (tl v)) :=
  a.drop Shift.start

theorem R.use (a : R i) {p : Val M B → OrdType hM → Prop}
    (d : ∀ {F : SortContext sig} {k : Val M F → Val M B} {y : Val M F → OrdType hM},
      Shift k → O y → D (fun v => p (k v) (y v))) :
    D (fun v => p v (i v)) := by
  have b : D (fun v : Val M B => ∃ y, i v = y ∧ p v y) := by
    apply D.exO
    exact (a Shift.start.more.more.more O.top).and (d Shift.start.more.more.more O.top)
  exact b.congr fun v => ⟨fun ⟨_,e,h⟩ => e.symm ▸ h,fun h => ⟨_,rfl,h⟩⟩

theorem R.reindex {p : Val M F → Val M B} (a : R i) (b : Shift p) :
    R (fun v => i (p v)) := fun d => a (d.chain b)

theorem PredOO.use {p : OrdType hM → OrdType hM → Prop}
    (d : PredOO p) (a : R i) (b : R j) : D (fun v => p (i v) (j v)) := by
  apply a.use (p := fun v x => p x (j v))
  intro F k y r t
  apply R.use (b.reindex r) (p := fun v z => p (y v) z)
  exact fun m n => d (t.reindex m) n

def PredOOO (p : OrdType hM → OrdType hM → OrdType hM → Prop) :=
  ∀ {B : SortContext sig} {x y z : Val M B → OrdType hM},
    O x → O y → O z → D (fun v => p (x v) (y v) (z v))

theorem PredOOO.use {p : OrdType hM → OrdType hM → OrdType hM → Prop}
    (d : PredOOO p) (a : R i) (b : R j) (c : R k) : D (fun v => p (i v) (j v) (k v)) := by
  apply a.use (p := fun v x => p x (j v) (k v))
  intro F f y r t
  apply R.use (b.reindex r) (p := fun v z => p (y v) z (k (f v)))
  intro G g z u w
  apply R.use (c.reindex (u.chain r)) (p := fun v a => p (y (g v)) (z v) a)
  exact fun m n => d (t.reindex (m.chain u)) (w.reindex m) n

theorem R.eq (a : R i) (b : R j) : D (fun v => i v = j v) :=
  PredOO.use (p := Eq) (fun x y => x.eq y) a b

theorem R.lt (a : R i) (b : R j) : D (fun v => ol (i v) (j v)) :=
  PredOO.use (p := ol) (fun x y => x.lt y) a b

theorem R.pack (a : R i) (b : R j) : R (fun v => OP.pack (i v) (j v)) := by
  intro F p y t u
  have d : PredOOO (@Link _ hM) := link_def
  exact (d.use (a.reindex t) (b.reindex t) u.graph).congr fun _ => link_iff

#print axioms R.pack

end IHMS2.Internal.Chart
