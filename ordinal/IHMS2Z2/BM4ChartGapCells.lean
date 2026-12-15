import IHMS2Z2.BM4ChartThinning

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

def Action (f : Obj hM X → Obj hM X) :=
  ∀ {U : OrdType hM → Obj hM X}, SetExpr X U → SetExpr X (fun v => f (U v))

/-- Cells and their lists are coded by sets of numbers of the inner model. -/
structure Gap (hM : Theory.Models M Z2) (X : Real M) where
  E : Obj hM X → Obj hM X → Prop
  V : Obj hM X → Obj hM X → Prop
  G : Obj hM X → Obj hM X → Prop
  mass : Obj hM X → Num M
  eDef : Binary E
  vDef : Binary V
  gDef : Binary G
  massDef : Weight mass
  cmp : ∀ a b, V a b ∨ V b a
  vt : ∀ {a b c}, V a b → V b c → V a c
  sound : ∀ {a b}, E a b → V a b
  fall : ∀ {a b}, G a b → below (mass b) (mass a)
  absorb : ∀ {a b c}, E a c → G b c → V a b → E a b
  vacant : Obj hM X
  val : Obj hM X → Obj hM X
  free : Obj hM X → Obj hM X
  allow : Obj hM X → Obj hM X → Prop
  valDef : Action val
  freeDef : Action free
  allowDef : Binary allow
  live : ∀ x, free x ≠ vacant
  eval : ∀ x, val (free x) = x
  all : ∀ x y, allow (free x) y ↔ G x y
  none : ∀ x, ¬allow vacant x
  sub : ∀ {a y}, allow a y → G (val a) y
  down : ∀ {a y z}, allow a y → V (val a) y → G y z → allow a z

namespace Gap
variable (D : Gap hM X)
variable {a b c : Obj hM X}

theorem present (e : D.allow a b) : a ≠ D.vacant := by
  intro k
  rw [k] at e
  exact D.none _ e

theorem vr (a) : D.V a a := (D.cmp a a).elim id id

def Keep (a b) := a = b ∨ b = D.vacant ∨
  (b ≠ D.vacant ∧ D.allow a (D.val b) ∧ D.V (D.val a) (D.val b))

def Open (a) := ∃ x, a = D.free x

noncomputable def height (a) := by
  classical
  exact if a = D.vacant then zero M else succ (D.mass (D.val a))

theorem height_iff (a n) : D.height a = n ↔
    (a = D.vacant ∧ zero M = n) ∨ (a ≠ D.vacant ∧ succ (D.mass (D.val a)) = n) := by
  unfold height
  split <;> simp [*]

theorem heightDef : Weight D.height := by
  intro U a
  apply NumExpr.ofGraph
  apply Scheme.congr (p := fun v => (U (fst v) = D.vacant ∧ zero M = number (snd v)) ∨
    (U (fst v) ≠ D.vacant ∧ succ (D.mass (D.val (U (fst v)))) = number (snd v)))
  · unfold Ne
    repeat' first | apply D.massDef | apply D.valDef | code_rule
  exact fun _ => (D.height_iff ..).symm

theorem keepDef : Binary D.Keep := by
  intro U V u v
  unfold Keep Ne
  repeat' first | apply D.vDef | apply D.allowDef | apply D.valDef | code_rule

theorem openDef : Query D.Open := by
  intro U u
  unfold Open
  repeat' first | apply D.freeDef | code_rule

theorem retain (e : D.Keep a b) (p : D.allow b c) : D.allow a c := by
  rcases e with rfl|rfl|⟨_,s,t⟩
  · exact p
  · exact (D.none _ p).elim
  · exact D.down s t (D.sub p)

theorem keepTrans (r : D.Keep a b) (s : D.Keep b c) : D.Keep a c := by
  rcases s with rfl|e|⟨l,p,t⟩
  · exact r
  · exact .inr (.inl e)
  refine .inr (.inr ⟨l,D.retain r p,?_⟩)
  rcases r with rfl|e|⟨_,_,v⟩
  · exact t
  · exact (D.present p e).elim
  · exact D.vt v t

theorem drops (r : D.Keep a b) (d : a ≠ b) : below (D.height b) (D.height a) := by
  rcases r with e|e|⟨l,p,_⟩
  · exact (d e).elim
  · subst b
    simp only [height,if_neg d]
    exact zero_below hM _
  · simp only [height,if_neg l,if_neg (D.present p)]
    exact succ_mono (hM := hM) (D.fall (D.sub p))

noncomputable def limits : Limits hM X :=
  ⟨D.height,D.Keep,D.Open,D.heightDef,D.keepDef,D.openDef,
    fun _ => .inl rfl,D.keepTrans,D.drops⟩

end Gap
end Inner
#print axioms Inner.Gap.limits

end IHMS2.Internal.Chart
