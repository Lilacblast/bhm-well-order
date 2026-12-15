import IHMS2Z2.BM4ChartSiteActions

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

namespace Arithmetic
open Mirror FiniteRules
variable {D : Type}


variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

def Uniform (r : Rule Nat) (s : Rule (Num M)) :=
  ∀ {P : Nat → Nat → Nat → Prop} {Q : Num M → Num M → Num M → Prop},
    Rel3 P Q → Rel3 (fun i j => r (P i j)) (fun i j => s (Q i j))

variable {R R' : Rule Nat} {S S' : Rule (Num M)}

theorem Uniform.fixed (d : Uniform R S) {P : Nat → Prop} {Q : Num M → Prop}
    (f : Rel1 P Q) : Rel1 (R P) (S Q) := by
  intro B x a e
  exact d (P := fun _ _ => P) (Q := fun _ _ => Q)
    (by intro _ _ _ _ _ _ _ _ _ i;exact f i) e e e

theorem Uniform.transport (d : Uniform R S) (t : TrueArithmetic M)
    (e : Bridge L J) (a : standard L) (b : J.lt = below) (c : Codes L.bit)
    (f : LocalRule R) (g : Nat → Prop) (ok : respects R g) :
    Rel1 (L.fact R) (J.fact S) ∧ respects S (J.fact S) ∧ ∀ i, L.fact R i → g i := by
  have r : Rel3 (mask (· < ·) L.bit) (mask below J.bit) := by
    intro B i j k l m n p q u
    exact (u.lt p).and (e.bit q u)
  have y : Rel1 (L.fact R) (J.fact S) := e.fact a b (d r)
  have h : respects R (L.fact R) := by
    rw [fact,a.2.1]
    exact f.closed c
  refine ⟨y,transfer (p := respects R (L.fact R)) t
    (Law.all (Law.imp (d.fixed y Twin.top) (y Twin.top))) h,?_⟩
  rw [fact,a.2.1]
  exact fun _ k => sound c f.mono ok k

def anyRow (n : Nat) (P : Nat → Prop) := ∃ h, h ≤ n ∧ P h

theorem anyNext (n : Nat) (P : Nat → Prop) :
    anyRow (n+1) P ↔ anyRow n P ∨ P (n+1) := by
  constructor
  · rintro ⟨h,d,t⟩
    rcases Nat.lt_or_eq_of_le d with u|rfl
    · exact .inl ⟨h,Nat.le_of_lt_succ u,t⟩
    exact .inr t
  rintro (⟨h,d,t⟩|t)
  · exact ⟨h,by omega,t⟩
  exact ⟨_,Nat.le_refl _,t⟩

theorem sameTruth (r : Prop) :
    Law (fun _ : Val fullModel B => r) (fun _ : Val M B => r) := by
  have t : Law (fun _ : Val fullModel B => (0:Nat) = 0)
      (fun _ : Val M B => numeral M 0 = numeral M 0) := (Twin.lit 0).eq (Twin.lit 0)
  by_cases h : r
  · exact t.congr (fun _ => by simp [h]) (fun _ => by simp [h])
  exact t.neg.congr (fun _ => by simp [h]) (fun _ => by simp [h])

theorem rowsLaw (n : Nat) {P : Val fullModel B → Nat → Prop} {Q : Val M B → Nat → Prop}
    (d : ∀ h, Law (fun v => P v h) (fun v => Q v h)) :
    Law (fun v => anyRow n (P v)) (fun v => anyRow n (Q v)) := by
  induction n with
  | zero => exact (d 0).congr (fun _ => by simp [anyRow]) (fun _ => by simp [anyRow])
  | succ n ih =>
    exact (ih.or (d _)).congr (fun _ => (anyNext ..).symm) (fun _ => (anyNext ..).symm)

theorem premise {P : Nat → Nat → Nat → Prop} {Q : Num M → Num M → Num M → Prop}
    (d : Rel3 P Q) (i : Twin x a) (j : Twin y b) (k : Value z c) :
    Law (fun v => P (x v) (y v) (z v)) (fun v => Q (a v) (b v) (c v)) :=
  k.bind (r := fun v => P (x v) (y v)) (s := fun v => Q (a v) (b v))
    (d i.up j.up Twin.top)

end Arithmetic
#print axioms Arithmetic.Uniform.transport
#print axioms Arithmetic.rowsLaw

end IHMS2.Internal.Chart
