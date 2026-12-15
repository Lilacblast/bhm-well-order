import BHM.CrossLayer
import BHM.ArrayWell
import BHMOrdinal.BM4Moves
import BHMOrdinal.Rank
import Mathlib.SetTheory.Ordinal.Family

namespace BHM.OrdinalComparison
open IHMS2 IHMS2.Columns IHMS2.Copies IHMS2.BM4Bridge
open YesMetaZFC.BMS StabilityFrame Z2BM4

/-- Finite terms only, including the empty matrix. -/
abbrev FiniteTerm := Subtype (fun L => BHM.Standard (some L))
def earlier (x y : FiniteTerm) := MatLT x.val y.val

instance finiteWO : IsWellOrder FiniteTerm earlier where
  wf := by
    let f : FiniteTerm → BHM.Term := fun x => ⟨some x.val,x.property⟩
    exact InvImage.wf f BHM.wellFounded
  trichotomous x y noXY noYX := by
    rcases matTri x.val y.val with l|e|l
    · exact False.elim (noXY l)
    · exact Subtype.ext e
    · exact False.elim (noYX l)

noncomputable def bhmOrdinal : Ordinal.{0} := Ordinal.type earlier

instance bmWO : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := bm4WellOrdered.wellFounded
  trichotomous x y noXY noYX := (bm4WellOrdered.trichotomy x y).resolve_right
    (fun h => h.elim noXY noYX)

theorem lower : z2Ordinal ≤ bhmOrdinal := by
  rw [z2_eq_bm4]
  change Ordinal.type GeneratedStrictDescent ≤ Ordinal.type earlier
  apply Ordinal.type_le_iff'.mpr
  exact ⟨RelEmbedding.ofMonotone (fun x : GeneratedArray =>
    (⟨code x,BM4Bridge.std x⟩ : FiniteTerm)) (fun _ _ t => ltOfEarlier t)⟩

#print axioms lower

/-- The order embedding used in lower misses the finite BHM term 01001. -/
theorem bm4Proper : BHM.Standard (some BHM.zeroReturn) ∧
    ∀ a : GeneratedArray, code a ≠ BHM.zeroReturn := by
  refine ⟨BHM.zeroReturnStandard, ?_⟩
  intro a e
  apply BHM.zeroReturnNotOrdinary BHM.Ordinary.short
  rw [← e]
  exact BM4Bridge.fromBM4 a.property

/-- Every proper segment has one finite bound on the number of rows,
    including the auxiliary address row. The histories may start higher. -/
theorem boundedSegment (x : FiniteTerm) :
    ∃ m : Nat, 0 < m ∧ ∀ y : FiniteTerm, earlier y x →
      ∃ i, History.matrix m i = BHM.number 0 y.val := by
  have fin (a : FiniteTerm) : Columns.Finite (BHM.number 0 a.val) := by
    obtain ⟨_,_,_,v⟩ := (show BHM.Invariant _ from a.property.valid)
    exact v
  obtain ⟨n,g⟩ := shapeOf (fin x)
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro y e
  obtain ⟨k,f⟩ := shapeOf (fin y)
  have l := heightBound f g ((BHM.number_strict _ _ _).mpr e)
  exact History.onto y.property (Nat.succ_pos _)
    (fun _ hx j d => f.2 _ hx j (Nat.le_trans l (Nat.le_trans (Nat.le_succ _) d)))

/-- The histories need not be unique. We choose one for each element
    and obtain an embedding of the whole segment below one BM4 bound. -/
theorem segment_lt (x : FiniteTerm) : Ordinal.typein earlier x < z2Ordinal := by
  classical
  obtain ⟨m,h,b⟩ := boundedSegment x
  obtain ⟨top,r,lt,mono⟩ := History.boundedRank m h
  let D := {y : FiniteTerm // earlier y x}
  let ix (y : D) := (b y.val y.property).choose
  have ix_eq (y : D) : History.matrix m (ix y) = BHM.number 0 y.val.val :=
    (b y.val y.property).choose_spec
  let f (y : D) : {a : GeneratedArray // GeneratedStrictDescent a top} :=
    ⟨r (ix y),lt _⟩
  rw [z2_eq_bm4]
  refine lt_of_le_of_lt ?_ (Ordinal.typein_lt_type GeneratedStrictDescent top)
  rw [←Ordinal.type_subrel,←Ordinal.type_subrel]
  apply Ordinal.type_le_iff'.mpr
  refine ⟨RelEmbedding.ofMonotone f ?_⟩
  intro y z l
  change GeneratedStrictDescent (r (ix y)) (r (ix z))
  apply mono
  rw [History.Lead,ix_eq,ix_eq]
  exact (BHM.number_strict _ _ _).mpr l

theorem upper : bhmOrdinal ≤ z2Ordinal := by
  apply le_of_not_gt
  intro h
  obtain ⟨x,e⟩ := Ordinal.typein_surj earlier h
  exact (ne_of_lt (segment_lt x)) e

/-- The limit is the order type of all finite standard BHM matrices.
    The formal start symbol Limit is excluded. -/
theorem bhm_eq_z2 : bhmOrdinal = z2Ordinal := le_antisymm upper lower

theorem bhm_eq_bm4 : bhmOrdinal = bm4Ordinal := bhm_eq_z2.trans z2_eq_bm4

/-- Finite outputs of the executable engine, with trailing zeros identified. -/
abbrev FiniteArray := {a : Engine.Data // Engine.Displayed (some a)}
def arrayEarlier (x y : FiniteArray) := Engine.lt (some x.val) (some y.val) = true

def decoded (x : FiniteArray) : FiniteTerm :=
  ⟨Engine.read x.val, (Engine.displayedIff.mp x.property).2.2⟩

theorem decoded_bijective : Function.Bijective decoded := by
  constructor
  · intro x y h
    obtain ⟨a,l,_⟩ := Engine.displayedIff.mp x.property
    obtain ⟨b,r,_⟩ := Engine.displayedIff.mp y.property
    have e := (Engine.canonicalEq a b).mpr (congrArg some (congrArg Subtype.val h))
    exact Subtype.ext (Option.some.inj (l.symm.trans (e.trans r)))
  · rintro ⟨t,s⟩
    obtain ⟨⟨a,p⟩,h⟩ := Engine.valueOnto ⟨some t,s⟩
    have e : Engine.decode a = some t := congrArg Subtype.val h
    cases a with
    | none => cases e
    | some a => exact ⟨⟨a,p⟩, Subtype.ext (Option.some.inj e)⟩

theorem decoded_iff (x y : FiniteArray) : earlier (decoded x) (decoded y) ↔ arrayEarlier x y :=
  (Engine.ltIff (Engine.displayedIff.mp x.property).1 (Engine.displayedIff.mp y.property).1).symm

instance arrayWO : IsWellOrder FiniteArray arrayEarlier where
  wf := Subrelation.wf (fun {x y} h => (decoded_iff x y).mpr h) (InvImage.wf decoded finiteWO.wf)
  trichotomous x y l r := decoded_bijective.1 (finiteWO.trichotomous _ _
    (fun h => l ((decoded_iff x y).mp h)) (fun h => r ((decoded_iff y x).mp h)))

theorem array_eq_z2 : Ordinal.type arrayEarlier = z2Ordinal := by
  let i : RelIso arrayEarlier earlier :=
    ⟨Equiv.ofBijective decoded decoded_bijective, fun {x y} => decoded_iff x y⟩
  exact i.ordinalType_congr.trans bhm_eq_z2

#print axioms upper
#print axioms bhm_eq_z2
end BHM.OrdinalComparison
