import IHMS2Z2.BM4ChartGateRecords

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

variable {U V W : OrdType hM → SetOf hM X}

variable {R S T : SetOf hM X}

variable {L : Num M → SetOf hM X → SetOf hM X → Prop}
variable {i' j' n m : Num M}
open DiagramColumns (below_succ below_zero)

variable {A B C D F G Y Z : Obj hM X}
variable {E H : Obj hM X → Obj hM X → Prop}

namespace Grid
open Mirror
variable {w h j : Nat} {i k l : Num M}

open Word Letter

theorem keyEq (p : KeyPrefix A B n) (q : below (pos w j i) n) :
    height w A j i = height w B j i := by
  unfold height key
  rw [(p _ q).1,(p _ q).2]

theorem onEq (v : ∀ j, j < h → ∀ t, (below t k ∨ t = k) →
    height w A j t = height w B j t) (i) : On w A h i k ↔ On w B h i k := by
  induction h generalizing i with
  | zero => rw [On,On]
  | succ j ih =>
    have a := ih (fun m l => v m (Nat.lt_succ_of_lt l))
    have b := v j (Nat.lt_succ_self _)
    rw [On,On]
    constructor
    · rintro ⟨q,r⟩
      refine ⟨(a i).mp q,fun t s e => ?_⟩
      rw [←b i q.le,←b t s.le]
      exact r _ ((a _).mpr s) e
    rintro ⟨q,r⟩
    refine ⟨(a i).mpr q,fun t s e => ?_⟩
    rw [b i q.le,b t s.le]
    exact r _ ((a _).mp s) e

theorem gateEq (c : TrueArithmetic M) (u : h < w) (p : KeyPrefix A B (pos w h k)) (i) :
    Gate w A h i k ↔ Gate w B h i k := by
  have a := onEq (A := A) (B := B) (k := k) (w := w) (h := h)
    (fun j d t l => keyEq p (earlier hM c d u t k l))
  have b (t : Num M) (r : below t k) : height w A h t = height w B h t :=
    keyEq p (within c u t k r)
  constructor
  · rintro ⟨q,r⟩
    refine ⟨(a i).mp q,fun t s e l => ?_⟩
    rw [←b i (below_trans hM e l),←b t l]
    exact r _ ((a _).mpr s) e l
  rintro ⟨q,r⟩
  refine ⟨(a i).mpr q,fun t s e l => ?_⟩
  rw [b i (below_trans hM e l),b t l]
  exact r _ ((a _).mp s) e l

open scoped Classical
noncomputable def role (w h : Nat) (A : Obj hM X) (n : Num M) : Role :=
  if n = pos w h (zero M) then .base
  else if ∃ k, n = pos w h k ∧ Gate w A h (zero M) k then .active else .idle

theorem sync (c : TrueArithmetic M) (u : h < w) (p : KeyPrefix A B n) :
    role w h A n = role w h B n := by
  have e : (∃ k, n = pos w h k ∧ Gate w A h (zero M) k) ↔
      (∃ k, n = pos w h k ∧ Gate w B h (zero M) k) := by
    apply exists_congr
    intro k
    by_cases f : n = pos w h k
    · subst n
      rw [gateEq c u p]
    simp [f]
  unfold role
  simp only [e]

def Promoted (w h : Nat) (P A C : Obj hM X) (n : Num M) :=
  Move P A C n (role w h A)

theorem promotedOrder {P Q s b d : Obj hM X} (c : TrueArithmetic M) (u : h < w)
    (r : Promoted w h P A C n) (t : Promoted w h Q B D n)
    (p : Before (Tape.bound P) (left s)) (q : Before (Tape.bound Q) (left s)) :
    (lex (order hM X)).le (Tape.printWord P A) (Tape.printWord Q B) ↔
      (lex (order hM X)).le (Tape.printWord (Tape.push P s b) C)
        (Tape.printWord (Tape.push Q s d) D) :=
  Move.reflect r t p q (fun _ _ _ e => sync c u e)

end Grid
end Inner
#print axioms Inner.Grid.sync
#print axioms Inner.Grid.promotedOrder

end IHMS2.Internal.Chart
