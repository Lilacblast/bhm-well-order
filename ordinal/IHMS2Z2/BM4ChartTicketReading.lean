import IHMS2Z2.BM4ChartTicketFields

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

namespace Letter
open scoped Classical
variable {P Q R s t : Obj hM X}

noncomputable def index (x : Obj hM X) := read (name x)

def Fits (P x : Obj hM X) :=
  if kind x = zero M then below (index x) (Tape.count P) else index x = zero M

noncomputable def renderName (P x : Obj hM X) :=
  if kind x = zero M then Tape.slot P (index x) else token hM X (zero M)

noncomputable def render (P x : Obj hM X) := field (kind x) (renderName P x) (payload x)

theorem fitsDef : Binary (@Fits M hM X) := by
  intro U V a b
  apply Scheme.congr (p := fun v =>
    (kind (V v) = zero M → below (index (V v)) (Tape.count (U v))) ∧
    (¬kind (V v) = zero M → index (V v) = zero M))
  · unfold kind index name Tape.count
    repeat' first | apply Word.lenDef | pair_rule
  intro v
  unfold Fits
  split <;> simp_all only [not_true_eq_false,not_false_eq_true,true_implies,
    false_implies,and_true,true_and]

theorem renderDef (u : SetExpr X U) (v : SetExpr X V) :
    SetExpr X (fun w => render (U w) (V w)) := by
  unfold render renderName field kind payload Tape.slot index name
  repeat' first | apply SetExpr.branch | pair_rule

theorem keep (p : Tape.Prefix P Q) (a : Fits P A) : render Q A = render P A := by
  unfold render renderName
  by_cases l : kind A = zero M
  · rw [if_pos l,if_pos l,p.2 _ (by simpa only [Fits,if_pos l] using a)]
  simp [l]

theorem names (p : Tape.Prefix P R) (q : Tape.Prefix Q R) (g : Tape.Good R)
    (a : Fits P A) (b : Fits Q B) (d : kind A = kind B) :
    (Tape.stamps hM X).le (renderName P A) (renderName Q B) ↔
    (Scale.natural hM X).le (name A) (name B) := by
  unfold Fits at a b
  unfold renderName
  rw [d] at a ⊢
  by_cases e : kind B = zero M
  · rw [if_pos e] at a b
    rw [if_pos e,if_pos e]
    have f := Tape.common g p q a b
    rw [Tape.numericLE] at f
    exact f.trans (below_succ hM _ _).symm
  rw [if_neg e] at a b
  rw [if_neg e,if_neg e]
  exact iff_of_true ((Tape.stamps hM X).refl _)
    (by change below (index A) (succ (index B));rw [a,b];exact self_succ hM _)

theorem sign (p : Tape.Prefix P R) (q : Tape.Prefix Q R) (g : Tape.Good R)
    (a : Fits P A) (b : Fits Q B) :
    (order hM X).le (render P A) (render Q B) ↔ (localOrder hM X).le A B := by
  rw [order,localOrder,compare,compare]
  simp only [render,kind_field,name_field,payload_field]
  by_cases d : kind A = kind B
  · simp only [Scale.Lt,Scale.Tie,names p q g a b d,names q p g b a d.symm]
  simp [d]

theorem hit (c : Tape.Cut P n R) (a : Fits P A) (l : kind A = zero M) :
    Before (left (name (render P A))) R ↔ below (index A) n := by
  rw [render,name_field,renderName,if_pos l]
  exact c _ (by simpa only [Fits,if_pos l] using a)

end Letter
end Inner
#print axioms Inner.Letter.sign
#print axioms Inner.Letter.hit

end IHMS2.Internal.Chart
