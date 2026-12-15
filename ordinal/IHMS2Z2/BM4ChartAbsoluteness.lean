import IHMS2Z2.BM4ChartIntermediates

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

namespace Machine
open Ledger
variable {A : Rel hM}

variable {P : OrdType hM → Prop} {cut : OrdType hM} {C : OrdType hM → OrdType hM → Prop}

theorem transport (d : PredOOO A) (f : Stable A) (h : MapHull P cut C)
    (g : Adequate (Eval A) P) :
    ∀ z c x y a b, C z c → C x a → C y b → (Eval A z x y ↔ Eval A c a b) := by
  have m : PredO (fun z => ∀ c x y a b, C z c → C x a → C y b →
      (Eval A z x y ↔ Eval A c a b)) := by
    have u : PredOO C := h.represented
    have v : PredOOO (Eval A) := evalDef d
    intro B z i
    repeat' first | apply u | apply v | chart_rule
  apply m.ind
  intro z ih c x y a b l i j
  rw [eqn d z,eqn d c]
  have r := h.right (h.right l)
  exact transportGate h g f i j l (h.left l) (h.left r) (h.left (h.right r))
    (h.right (h.right r)) (fun m u {_ _ _ _ _} s t v => ih m u _ _ _ _ _ s t v)

/-- Reading a real is diagonal application at a natural slot. -/
def Bit (A : Rel hM) (c : OrdType hM) (n : Num M) :=
  Eval A c (natO hM n) (natO hM n)

theorem bitDef (d : PredOOO A) (c : OrdType hM) : Def (Bit A c) :=
  evalDef d (O.const c) (O.nat T.top) (O.nat T.top)

structure Reflects (A : Rel hM) (P : OrdType hM → Prop) (cut : OrdType hM)
    (C : OrdType hM → OrdType hM → Prop) : Prop extends MapHull P cut C where
  eval : ∀ {z c x y a b}, C z c → C x a → C y b → (Eval A z x y ↔ Eval A c a b)

theorem Reflects.bit (h : Reflects A P cut C) (s : C z c) (n : Num M) :
    Bit A z n ↔ Bit A c n := h.eval s (h.num n) (h.num n)

/-- A hull preserving evaluation can simultaneously meet any additional
    requirements supplied by a definable family of Skolem operations. -/
theorem reflection (d : PredOOO A) (f : Stable A) {K : (OrdType hM → Prop) → Prop}
    (k : Can K) : ∃ P cut C, Reflects A P cut C ∧ K P := by
  obtain ⟨P,q,C,h,g,m⟩ := (k.and (close (evalDef d))).obtainHull
  exact ⟨P,q,C,⟨h,fun {_ _ _ _ _ _} => transport d f h (m h.paired) _ _ _ _ _ _⟩,g⟩

end Machine

#print axioms Machine.reflection
#print axioms Machine.Reflects.bit

end IHMS2.Internal.Chart
