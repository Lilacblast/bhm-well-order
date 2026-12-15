import IHMS2Z2.BM4ChartInnerTruth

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

open OP Machine
variable {X : Real M}

namespace Inner

variable {i j k : OrdType hM → OrdType hM} {f g : OrdType hM → Num M}
variable {p r : OrdType hM → Prop}

open Item1StructuralExample (SortName)

private theorem closeAll {φ : OpenFormula sig F}
    (s : ∀ η : Env (model hM X) [] F, φ.satisfies η) :
    (Metatheory.Formula.forall_close φ).satisfies (Env.empty (M := model hM X)) := by
  induction F with
  | nil => exact s _
  | cons t F ih =>
    rw [Metatheory.Formula.forall_close_cons]
    apply ih
    exact fun η => (Formula.satisfies_forallFreeTop η φ).mpr fun x => s (η.pushFree x)

theorem SetOf.ind (U : SetOf hM X) (e : U.has (zero M))
    (s : ∀ n, U.has n → U.has (succ n)) : ∀ n, U.has n := by
  obtain ⟨c,rfl⟩ := nameOf U
  exact Def.ind (bitDef (defs (Arithmetic hM X)) c) hM e s

/-- Inside any model and relative to any one real, a model of the full
    schema, with literally the same number sort and arithmetic operations. -/
theorem modelZ2 (hM : Theory.Models M Z2) (X : Real M) : Theory.Models (model hM X) Z2 := by
  intro φ law
  cases law with
  | nonzero => exact hM _ .nonzero
  | injective => exact hM _ .injective
  | predecessor => exact hM _ .predecessor
  | addZero => exact hM _ .addZero
  | addSucc => exact hM _ .addSucc
  | mulZero => exact hM _ .mulZero
  | mulSucc => exact hM _ .mulSucc
  | extensionality => exact fun _ _ h => SetOf.ext h
  | induction => exact fun U e => SetOf.ind U e.1 e.2
  | @comprehension F a =>
    apply closeAll
    intro η
    obtain ⟨P,r⟩ := (openAt η a).make
    refine ⟨P,?_⟩
    intro n
    let ν := (η.pushBound (sort := S) P).pushBound (sort := N) n
    simp only [Formula.satisfies]
    rw [Formula.satisfies_substitute]
    apply (r n).trans
    apply Iff.of_eq
    apply congrArg (fun e : Env (model hM X) [] (N::F) => a.satisfies e)
    apply Env.ext
    · intro _ v
      cases v
    · intro _ v
      cases v <;> rfl

theorem relative (hM : Theory.Models M Z2) (X : Real M) :
    Theory.Models (model hM X) Z2 ∧
    (∃ U : Real (model hM X), ∀ n, member (M := model hM X) n U ↔ member (M := M) n X) ∧
    (∀ U : Real (model hM X), ∃ Y : Real M, ∀ n, member n Y ↔ member (M := model hM X) n U) :=
  ⟨modelZ2 hM X,retained hM X,fun U => SetOf.ambient U⟩

end Inner

#print axioms Inner.modelZ2
#print axioms Inner.relative

end IHMS2.Internal.Chart
