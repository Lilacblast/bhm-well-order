import IHMS2Z2.BM4ChartRowAddresses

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

/-- The numerical path key of a mark is zero regardless of its ticket.
    On a plain table every other field is an ordinary number. -/
noncomputable def key (x : Obj hM X) : Num M := by
  classical
  exact if kind x = zero M then zero M else succ (payload x)

theorem keyDef : Weight (@key M hM X) := by
  intro U a
  apply NumExpr.ofGraph
  apply Scheme.congr (p := fun v =>
    (kind (U (fst v)) = zero M → zero M = number (snd v)) ∧
    (¬kind (U (fst v)) = zero M → succ (payload (U (fst v))) = number (snd v)))
  · unfold kind payload
    repeat' pair_rule
  intro v
  unfold key
  split <;> simp_all only [not_true_eq_false,not_false_eq_true,true_implies,
    false_implies,and_true,true_and]

noncomputable def height (w : Nat) (A : Obj hM X) (j : Nat) (i : Num M) :=
  key (item A (pos w j i))

theorem heightDef (w j : Nat) (a : SetExpr X U) (d : NumExpr X f) :
    NumExpr X (fun t => height w (U t) j (f t)) := by
  unfold height
  apply keyDef
  apply itemDef a
  exact posDef w j d

def On (w : Nat) (A : Obj hM X) : Nat → Num M → Num M → Prop
  | 0, x, z => below x z ∨ x = z
  | j+1, x, z => On w A j x z ∧
    ∀ y, On w A j y z → below x y → below (height w A j x) (height w A j y)

def Gate (w : Nat) (A : Obj hM X) (j : Nat) (x z : Num M) :=
  On w A j x z ∧ ∀ y, On w A j y z → below x y → below y z →
    below (height w A j x) (height w A j y)

theorem onDef (w j : Nat) (a : SetExpr X U) (d : NumExpr X f) (e : NumExpr X g) :
    Form X (fun t => On w (U t) j (f t) (g t)) := by
  induction j generalizing U f g with
  | zero => simp only [On];code_solve
  | succ j ih =>
    simp only [On]
    repeat' first | apply ih | apply heightDef | code_rule

theorem gateDef (w j : Nat) (a : SetExpr X U) (d : NumExpr X f) (e : NumExpr X g) :
    Form X (fun t => Gate w (U t) j (f t) (g t)) := by
  unfold Gate
  repeat' first | apply onDef | apply heightDef | code_rule

theorem On.lower (q : On w A h i k) (u : j ≤ h) : On w A j i k := by
  induction u with
  | refl => exact q
  | step _ ih =>
    rw [On] at q
    exact ih q.1

theorem On.le (q : On w A h i k) : below i k ∨ i = k := by
  have a := q.lower (Nat.zero_le _)
  rwa [On] at a

theorem On.here (hM : Theory.Models M Z2) (w : Nat) (A : Obj hM X) (h : Nat) (k : Num M) :
    On w A h k k := by
  induction h with
  | zero => rw [On];exact .inr rfl
  | succ j ih =>
    rw [On]
    exact ⟨ih,fun i t e => (t.le.elim (fun r => below_irrefl hM _ (below_trans hM r e))
      (fun r => below_ne hM e r.symm)).elim⟩

theorem next (p : below i k) :
    On w A (h+1) i k ↔ Gate w A h i k ∧ below (height w A h i) (height w A h k) := by
  rw [On]
  constructor
  · exact fun ⟨l,b⟩ => ⟨⟨l,fun _ d t _ => b _ d t⟩,b _ (On.here hM _ _ _ _) p⟩
  exact fun ⟨⟨l,b⟩,e⟩ => ⟨l,fun j d t => d.le.elim (b _ d t) (fun q => q.symm ▸ e)⟩

end Grid
end Inner
#print axioms Inner.Grid.next
#print axioms Inner.Grid.gateDef

end IHMS2.Internal.Chart
