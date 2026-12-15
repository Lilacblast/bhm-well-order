import IHMS2Z2.BM4ChartPromotionBooks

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

/-- Indices are external and zero corresponds to the first positive level.
    old x p stores the pair (stamp, bare source). fresh x y relates a site
    to a new numerical exit before projecting it. -/
structure Registry (hM : Theory.Models M Z2) (X : Real M) where
  le : Obj hM X → Obj hM X → Prop
  leDef : Binary le
  geo : Nat → Obj hM X → Prop
  geoDef : ∀ i, Query (geo i)
  proj : Nat → Obj hM X → Obj hM X → Prop
  projDef : ∀ i, Binary (proj i)
  old : Nat → Obj hM X → Obj hM X → Prop
  oldDef : ∀ i, Binary (old i)
  fresh : Nat → Obj hM X → Obj hM X → Prop
  freshDef : ∀ i, Binary (fresh i)

namespace Registry
variable (D : Registry hM X) (i : Nat) (P : Obj hM X → Prop)

def DrawAt (x y) := P y ∧ D.proj i x y
def FamilyAt (x y) := ∃ z, D.fresh i x z ∧ D.DrawAt i P z y
def PayAt (x) := ∀ p, D.old i x p → ∀ y, D.DrawAt i P (right p) y →
  Stamp.Book D.le (D.FamilyAt i P) (left p) y

theorem drawDef (d : Query P) : Binary (D.DrawAt i P) := by
  intro _ _ _ _
  unfold DrawAt
  repeat' first | apply D.projDef | apply d | code_rule

theorem familyDef (d : Query P) : Binary (D.FamilyAt i P) := by
  intro _ _ _ _
  unfold FamilyAt
  repeat' first | apply D.freshDef | apply D.drawDef i P d | code_rule

theorem payDef (d : Query P) : Query (D.PayAt i P) := by
  intro _ _
  unfold PayAt
  repeat' first | apply Stamp.bookDef D.leDef (D.familyDef i P d) |
    apply D.drawDef i P d | apply D.oldDef | pair_rule

def prior : Nat → Obj hM X → Prop
  | 0 => fun _ => True
  | i+1 => fun x => prior i x ∧ D.PayAt i (fun y => D.geo i y ∧ prior i y) x

def Level (x) := D.geo i x ∧ D.prior i x
def Paid := D.PayAt i (D.Level i)
def Draw := D.DrawAt i (D.Level i)
def Family := D.FamilyAt i (D.Level i)

theorem priorDef : Query (D.prior i) := by
  induction i with
  | zero => exact fun _ => Form.truth X
  | succ i ih =>
    have d : Query (D.Level i) := by
      intro _ a
      exact (D.geoDef i a).and (ih a)
    intro _ b
    exact (ih b).and (D.payDef i _ d b)

theorem levelDef : Query (D.Level i) := by
  intro _ b
  exact (D.geoDef i b).and (D.priorDef i b)

theorem levelRule (x) : D.Level i x ↔ D.geo i x ∧ ∀ j, j < i → D.Paid j x := by
  have eq : D.prior i x ↔ ∀ j, j < i → D.Paid j x := by
    induction i with
    | zero => exact ⟨fun _ j l => by omega,fun _ => trivial⟩
    | succ i ih =>
      change (D.prior i x ∧ D.Paid i x) ↔ _
      rw [ih]
      exact ⟨fun u j l => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l)).elim
        (fun a => u.1 _ a) (fun a => a.symm ▸ u.2),
        fun u => ⟨fun j l => u j (by omega),u i (by omega)⟩⟩
  exact and_congr Iff.rfl eq

theorem family : Binary (D.Family i) := D.familyDef i _ (D.levelDef i)
theorem draw : Binary (D.Draw i) := D.drawDef i _ (D.levelDef i)

theorem payment {x p y : Obj hM X} (t : D.Level (i+1) x)
    (r : D.old i x p) (q : D.Draw i (right p) y) :
    Stamp.Book D.le (D.Family i) (left p) y :=
  ((D.levelRule _ x).mp t).2 i (Nat.lt_succ_self i) p r y q

end Registry
end Inner
#print axioms Inner.Registry.levelDef
#print axioms Inner.Registry.levelRule
#print axioms Inner.Registry.payment

end IHMS2.Internal.Chart
