import IHMS2Z2.BM4ChartEvaluation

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
variable {E D' : OrdType hM → OrdType hM → OrdType hM → Prop}

variable {P : OrdType hM → Prop} {q : OrdType hM} {C : OrdType hM → OrdType hM → Prop}

noncomputable def numeral (M : Structure.{0,0,0,0} sig) : Nat → Num M
  | 0 => zero M
  | n+1 => succ (numeral M n)

noncomputable def tag (hM : Theory.Models M Z2) (n : Nat) := natO hM (numeral M n)

@[simp] theorem tag_eq {i j : Nat} : tag hM i = tag hM j ↔ i = j := by
  refine ⟨fun e => ?_,fun e => e ▸ rfl⟩
  have d := nat_inj e
  clear e
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact ((hM _ .nonzero) _ d.symm).elim
  | succ i ih =>
    cases j with
    | zero => exact ((hM _ .nonzero) _ d).elim
    | succ j => exact congrArg Nat.succ (ih ((hM _ .injective) _ _ d))

namespace MapHull

theorem num (h : MapHull P q C) (n : Num M) : C (natO hM n) (natO hM n) :=
  h.natural h.numbers n

theorem tagged (h : MapHull P q C) (i : Nat) : C (tag hM i) (tag hM i) :=
  h.num (numeral M i)

theorem mkPair (h : MapHull P q C) (s : C x a) (t : C y b) :
    C (pack x y) (pack a b) := h.pairing h.paired s t
theorem left (h : MapHull P q C) (s : C x a) : C (fst x) (fst a) :=
  (h.unpair h.paired s).1
theorem right (h : MapHull P q C) (s : C x a) : C (snd x) (snd a) :=
  (h.unpair h.paired s).2

theorem xpair (h : MapHull P q C) (s : ol x q) (t : ol y q) :
    ol (pack x y) q := h.target_pair h.paired s t

theorem tagTest (h : MapHull P q C) (s : C x a) (n : Nat) :
    (x = tag hM n ↔ a = tag hM n) := h.toCollapse.eq s (h.tagged n)

theorem hasParts (h : MapHull P q C) (u : P x) : P (fst x) ∧ P (snd x) :=
  h.paired.mp (by rw [rebuild]; exact u)

end MapHull

def Stable (G : Rel hM) :=
  ∀ {P q C}, MapHull P q C → ∀ {x y z a b c}, C x a → C y b → C z c →
    (G x y z ↔ G a b c)

#print axioms MapHull.num
#print axioms tag_eq

end IHMS2.Internal.Chart
