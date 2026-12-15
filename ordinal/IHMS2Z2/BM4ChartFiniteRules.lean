import IHMS2Z2.BM4ChartRestoration

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

namespace FiniteRules

abbrev Rule (D : Type) := (D → Prop) → D → Prop

variable {D : Type} {r : Rule D} {p q : D → Prop} {n : D}

def respects (r : Rule D) (p : D → Prop) := ∀ x, r p x → p x

def positive (r : Rule D) := ∀ ⦃p q : D → Prop⦄, (∀ x, p x → q x) → ∀ x, r p x → r q x

def mask (lt : D → D → Prop) (bit : D → D → Prop) (b c i : D) :=
  lt i b ∧ bit c i

def accepts (lt : D → D → Prop) (r : Rule D) (b : D) (p : D → Prop) :=
  ∀ i, lt i b → r p i → p i

def forced (lt bit : D → D → Prop) (r : Rule D) (i : D) :=
  ∃ b, ∀ c, accepts lt r b (mask lt bit b c) → mask lt bit b c i

variable {bit : Nat → Nat → Prop} {R : Rule Nat} {S : Nat → Prop} {x y z : Nat}

def Codes (bit : Nat → Nat → Prop) :=
  ∀ (P : Nat → Prop) (b : Nat), ∃ c, ∀ i, i < b → (bit c i ↔ P i)

abbrev derived (bit : Nat → Nat → Prop) := forced (· < ·) bit

/-- The semantic interpretation may quantify over arbitrary functions. Only
    the one-step rule on finite sets is needed for the arithmetic copy. -/
theorem sound (v : Codes bit) (u : positive R) (p : respects R S)
    (e : derived bit R x) : S x := by
  obtain ⟨b,f⟩ := e
  obtain ⟨c,d⟩ := v S b
  have g (i) (h : mask (· < ·) bit b c i) := (d i h.1).mp h.2
  exact g x (f c (fun i l w => ⟨l,(d i l).mpr (p i (u g i w))⟩))

theorem restrict (u : positive R) {b j : Nat} (l : j ≤ b)
    (t : accepts (· < ·) R b S) :
    accepts (· < ·) R j (fun i => i < j ∧ S i) :=
  fun i h d => ⟨h,t i (Nat.lt_of_lt_of_le h l) (u (fun _ f => f.2) i d)⟩

theorem bounded (v : Codes bit) (u : positive R) (e : derived bit R x) :
    ∃ j, ∀ b, j ≤ b → ∀ P, accepts (· < ·) R b P → P x := by
  obtain ⟨j,f⟩ := e
  refine ⟨j,fun b l P d => ?_⟩
  obtain ⟨c,g⟩ := v P j
  have z : mask (· < ·) bit j c = fun i => i < j ∧ P i := by
    funext i
    apply propext
    exact ⟨fun h => ⟨h.1,(g _ h.1).mp h.2⟩, fun h => ⟨h.1,(g _ h.1).mpr h.2⟩⟩
  have t := f c
  rw [z] at t
  exact (t (restrict u l d)).2

theorem combine (v : Codes bit) (u : positive R) (xs : List Nat)
    (e : ∀ x, x ∈ xs → derived bit R x) :
    ∃ j, ∀ b, j ≤ b → ∀ P, accepts (· < ·) R b P → ∀ x, x ∈ xs → P x := by
  induction xs with
  | nil => exact ⟨0,fun _ _ _ _ _ p => nomatch p⟩
  | cons x xs ih =>
    obtain ⟨j,f⟩ := bounded v u (e x List.mem_cons_self)
    obtain ⟨k,g⟩ := ih (fun _ t => e _ (List.mem_cons_of_mem _ t))
    refine ⟨max j k,fun b t P d y r => ?_⟩
    rcases List.mem_cons.mp r with rfl|r
    · exact f b (by omega) P d
    exact g b (by omega) P d _ r

theorem add (v : Codes bit) (u : positive R) (xs : List Nat)
    (e : ∀ x, x ∈ xs → derived bit R x)
    (rule : ∀ P, (∀ x, x ∈ xs → P x) → R P y) : derived bit R y := by
  obtain ⟨j,f⟩ := combine v u xs e
  exact ⟨j+y+1,fun _ d => d y (by omega) (rule _ (f _ (by omega) _ d))⟩

def finite (R : Rule Nat) :=
  ∀ P x, R P x → ∃ xs : List Nat, (∀ y, y ∈ xs → P y) ∧
    ∀ Q, (∀ y, y ∈ xs → Q y) → R Q x

theorem closed (v : Codes bit) (u : positive R) (f : finite R) :
    respects R (derived bit R) := by
  intro x h
  obtain ⟨xs,e,d⟩ := f _ _ h
  exact add v u xs e d

theorem least (v : Codes bit) (u : positive R) (f : finite R) :
    respects R (derived bit R) ∧ ∀ P, respects R P → ∀ x, derived bit R x → P x :=
  ⟨closed v u f,fun _ p _ r => sound v u p r⟩

end FiniteRules

#print axioms FiniteRules.least

end IHMS2.Internal.Chart
