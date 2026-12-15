import IHMS2Z2.BM4ChartMinimum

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

theorem Def.min {P : Num M → Prop} (d : Def P) (hM : Theory.Models M Z2)
    (e : ∃ x, P x) : ∃ x, P x ∧ ∀ y, below y x → ¬P y := by
  obtain ⟨A,g⟩ := d.set hM
  obtain ⟨x,h⟩ := e
  obtain ⟨i,b,l⟩ := FirstGap.leastNumber hM A ⟨x,(g _).mpr h⟩
  exact ⟨i,(g _).mp b,fun j a h => l j a ((g _).mpr h)⟩

theorem PredNO.formula {p : Num M → OrdType hM → Prop} (a : PredNO p) :
    ∃ F, ∃ φ : OrdinalNaming.FormulaOf F, ∃ η : Env M [] F,
      ∀ n l, OrdinalNaming.At φ η n l ↔ p n (typeOf hM l) := by
  have c : D (fun v : Val M [N,N,S,S] => p (hd v) (oh hM (tl v))) := a T.top O.top.lift
  obtain ⟨F,e,k,r⟩ := c
  let b : VariableSubstitution sig [N,N,S,S] [] (N :: N :: S :: S :: F) := fun i =>
    match i with
    | .here => .fvar .here
    | .there .here => .fvar (.there .here)
    | .there (.there .here) => .fvar (.there (.there .here))
    | .there (.there (.there .here)) => .fvar (.there (.there (.there .here)))
    | .there (.there (.there (.there i))) => nomatch i
  let f : VariableSubstitution sig F [] (N :: N :: S :: S :: F) :=
    fun i => .fvar (.there (.there (.there (.there i))))
  refine ⟨F,k.substitute (.map b f),⟨Assignment.empty,e⟩,fun n l => ?_⟩
  unfold OrdinalNaming.At
  rw [Formula.satisfies_substitute,←point_eq l]
  let v : Val M [N,N,S,S] :=
    (((Env.empty.pushBound l.code.order).pushBound l.code.field).pushBound l.point).pushBound n
  apply Iff.trans _ (r v)
  apply Iff.of_eq
  apply congrArg (fun z => k.satisfies z)
  apply Env.ext
  · intro _ q
    rcases q with _ | q
    · rfl
    rcases q with _ | q
    · rfl
    rcases q with _ | q
    · rfl
    rcases q with _ | q
    · rfl
    cases q
  · intro _ i; rfl

def PredOO (p : OrdType hM → OrdType hM → Prop) :=
  ∀ {B : SortContext sig} {x y : Val M B → OrdType hM}, O x → O y → D (fun v => p (x v) (y v))

structure Collapse (P : OrdType hM → Prop) (top : OrdType hM)
    (C : OrdType hM → OrdType hM → Prop) : Prop where
  represented : PredOO C
  src : ∀ {x y}, C x y → P x
  tgt : ∀ {x y}, C x y → ol y top
  forward : ∀ {x}, P x → ∃ y, C x y
  back : ∀ {y}, ol y top → ∃ x, C x y
  lt : ∀ {x y u v}, C x y → C u v → (ol x u ↔ ol y v)

theorem Collapse.eq {P : OrdType hM → Prop} {top C} (a : Collapse P top C)
    {x y u v} (b : C x y) (c : C u v) : x = u ↔ y = v := by
  constructor
  · rintro rfl
    exact ((OrdinalTypes.trichotomy hM y v).resolve_left fun e =>
      OrdinalTypes.irrefl hM x ((a.lt b c).mpr e)).resolve_right fun e =>
        OrdinalTypes.irrefl hM x ((a.lt c b).mpr e)
  · rintro rfl
    exact ((OrdinalTypes.trichotomy hM x u).resolve_left fun e =>
      OrdinalTypes.irrefl hM y ((a.lt b c).mp e)).resolve_right fun e =>
        OrdinalTypes.irrefl hM y ((a.lt c b).mp e)

/-- No sequence of representatives for the named ordinals is assumed. -/
theorem PredNO.collapse {p : Num M → OrdType hM → Prop} (a : PredNO p)
    (unique : ∀ {n x y}, p n x → p n y → x = y) :
    ∃ t C, Collapse (fun x => ∃ n, p n x) t C := by
  obtain ⟨_,φ,e,h⟩ := a.formula
  obtain ⟨A,eq,all,charts,sep⟩ := OrdinalNaming.canonical hM φ e p h unique
  have w := OrdinalTypes.namesWellOrdered hM A charts sep
  obtain ⟨t,g,ge⟩ := OrdinalTypes.wholeOrder hM A.order w
  let C := fun x y => ∃ i, member i A.order.field ∧ p i x ∧ point hM A.order i = y
  have repr {i} (l : member i A.order.field) : point hM A.order i = g.initial i :=
    (point_valid w l).trans (ge i l).symm
  refine ⟨t,C,?_,?_,?_,?_,?_,?_⟩
  · intro B x y b c
    unfold C
    apply D.ex
    exact (T.top.mem (T.const _)).and ((a T.top b.lift).and
      ((O.fixed A.order T.top).eq c.lift))
  · rintro _ _ ⟨i,_,r,_⟩
    exact ⟨i,r⟩
  · rintro _ _ ⟨i,l,_,rfl⟩
    rw [repr l]
    exact g.below i l
  · intro x b
    obtain ⟨i,l,r⟩ := (all x).mpr b
    exact ⟨_,i,l,eq ▸ r,rfl⟩
  · intro y e
    obtain ⟨i,l,rfl⟩ := g.covers _ e
    obtain ⟨u,v⟩ := A.total i l
    exact ⟨u,i,l,eq ▸ v,repr l⟩
  · rintro x _ u _ ⟨i,l,pi,rfl⟩ ⟨j,m,pj,rfl⟩
    rw [repr l,repr m,ol,←g.compare l m]
    exact (A.compare l m (show A.denotes i x by rwa [eq]) (show A.denotes j u by rwa [eq])).symm

#print axioms PredNO.collapse

end IHMS2.Internal.Chart
