import IHMS2Z2.BM4ChartRankSupply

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

open DiagramFormula (numberQuantifiers)

def Matches (hM : Theory.Models M Z2) (X : Real M) :
    (s : sig.SortSymbol) → Domain hM X s → M.Carrier s → Prop
  | .num, i, j => i = j
  | .set, U, V => ∀ n, U.has n ↔ member n V

theorem Matches.eq {a b : Domain hM X s} {x y : M.Carrier s}
    (u : Matches hM X s a x) (v : Matches hM X s b y) : a = b ↔ x = y := by
  cases s with
  | num =>
    change a = x at u
    change b = y at v
    rw [u,v]
  | set =>
    constructor
    · rintro rfl
      exact (hM _ .extensionality) x y (fun n => (u n).symm.trans (v n))
    · rintro rfl
      exact SetOf.ext fun n => (u n).trans (v n).symm

structure Sync (η : Env (model hM X) B F) (ρ : Env M B F) : Prop where
  bound : ∀ {s} (a : Variable B s), Matches hM X s (η.boundVal a) (ρ.boundVal a)
  free : ∀ {s} (a : Variable F s), Matches hM X s (η.freeVal a) (ρ.freeVal a)

variable {η : Env (model hM X) B F} {ρ : Env M B F}

theorem Sync.empty (hM : Theory.Models M Z2) (X : Real M) :
    Sync (hM := hM) (X := X) Env.empty Env.empty :=
  ⟨(fun a => nomatch a),(fun a => nomatch a)⟩

theorem Sync.number (d : Sync η ρ) (n : Num M) :
    Sync (η.pushBound (sort := N) n) (ρ.pushBound (sort := N) n) := by
  constructor
  · intro s i
    cases i with
    | here => exact rfl
    | there i => exact d.bound i
  · exact fun i => d.free i

theorem Sync.push (d : Sync η ρ) {x : Domain hM X s} {y : M.Carrier s}
    (e : Matches hM X s x y) :
    Sync (η.pushFree (sort := s) x) (ρ.pushFree (sort := s) y) := by
  constructor
  · exact fun i => d.bound i
  · intro t i
    cases i with
    | here => exact e
    | there i => exact d.free i

theorem Sync.term (e : Sync η ρ) :
    ∀ {s} (u : Term sig B F s), Matches hM X s (u.eval η) (u.eval ρ)
  | _, .bvar a => e.bound a
  | _, .fvar a => e.free a
  | _, .app Func.zero .nil => rfl
  | _, .app Func.succ (.cons x .nil) => congrArg (succ (M := M)) (term e x)
  | _, .app Func.add (.cons x (.cons y .nil)) => by
    have u : x.eval η = x.eval ρ := term e x
    have v : y.eval η = y.eval ρ := term e y
    change plus (M := M) (x.eval η) (y.eval η) = plus (x.eval ρ) (y.eval ρ)
    rw [u,v]
  | _, .app Func.mul (.cons x (.cons y .nil)) => by
    have u : x.eval η = x.eval ρ := term e x
    have v : y.eval η = y.eval ρ := term e y
    change times (M := M) (x.eval η) (y.eval η) = times (x.eval ρ) (y.eval ρ)
    rw [u,v]

theorem Sync.rel (e : Sync η ρ) : ∀ xs : Arguments sig B F [N,S],
    (model hM X).relInterp () (xs.eval η) ↔ M.relInterp () (xs.eval ρ)
  | .cons x (.cons y .nil) => by
    have u : x.eval η = x.eval ρ := e.term x
    have v : ∀ n, (y.eval η : SetOf hM X).has n ↔ member n (y.eval ρ) := e.term y
    exact (v (x.eval η)).trans (by rw [u];rfl)

theorem Sync.arithmetic (e : Sync η ρ) (φ : Formula sig B F) (w : numberQuantifiers φ = true) :
    φ.satisfies η ↔ φ.satisfies ρ := by
  induction φ with
  | falsum | truth => exact Iff.rfl
  | rel r xs => cases r;exact e.rel xs
  | equal x y => exact (e.term x).eq (e.term y)
  | neg _ ih => exact not_congr (ih e w)
  | conj _ _ a b => exact and_congr (a e (Bool.and_eq_true_iff.mp w).1) (b e (Bool.and_eq_true_iff.mp w).2)
  | disj _ _ a b => exact or_congr (a e (Bool.and_eq_true_iff.mp w).1) (b e (Bool.and_eq_true_iff.mp w).2)
  | imp _ _ a b => exact imp_congr (a e (Bool.and_eq_true_iff.mp w).1) (b e (Bool.and_eq_true_iff.mp w).2)
  | iff _ _ a b => exact iff_congr (a e (Bool.and_eq_true_iff.mp w).1) (b e (Bool.and_eq_true_iff.mp w).2)
  | forallE s φ ih =>
    cases s with
    | num => exact forall_congr' (fun n : Num M => ih (e.number n) w)
    | set => contradiction
  | existsE s φ ih =>
    cases s with
    | num => exact exists_congr (fun n : Num M => ih (e.number n) w)
    | set => contradiction

end Inner
#print axioms Inner.Sync.arithmetic

end IHMS2.Internal.Chart
