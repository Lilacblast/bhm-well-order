import IHMS2Z2.BM4ChartNumericOrder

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

def Whole (E : Obj hM X → Obj hM X → Prop) := Well E (fun _ => True)

theorem Whole.combine (a : Whole E) (d : Binary E) (b : Whole H) :
    Whole (fun x y => E x y ∧ H x y) := by
  intro F m v
  have q : Seq.Test hM X (fun i j => E (row F i) (row F j)) := by
    intro _ _ _ _
    apply d <;> code_solve
  obtain ⟨i,j,l,g⟩ := Seq.product q
    (Well.robust a (p := row F) (by code_solve) m)
    (Well.robust b (p := row F) (by code_solve) m)
  exact v _ _ l g

theorem Whole.map (a : Whole E) {f : Obj hM X → Obj hM X} (d : Action f) :
    Whole (fun x y => E (f x) (f y)) := by
  intro F m v
  obtain ⟨G,w⟩ := tabulate (f := fun i => f (row F i)) (by apply d;code_solve)
  apply a G (fun _ => trivial)
  intro i j l
  rw [w,w]
  exact v _ _ l

structure Scale (hM : Theory.Models M Z2) (X : Real M) where
  le : Obj hM X → Obj hM X → Prop
  defn : Binary le
  total : ∀ x y, le x y ∨ le y x
  tr : ∀ {x y z}, le x y → le y z → le x z

namespace Scale
variable (D J : Scale hM X)
def Lt (x y) := ¬D.le y x
def Tie (x y) := D.le x y ∧ D.le y x

theorem refl (x) : D.le x x := (D.total x x).elim id id
theorem ltToLe (e : D.Lt A B) : D.le A B := (D.total _ _).resolve_right e

def pull (f : Obj hM X → Obj hM X) (d : Action f) : Scale hM X where
  le x y := D.le (f x) (f y)
  defn := by intro _ _ _ _;repeat' first | apply D.defn | apply d | code_rule
  total x y := D.total _ _
  tr := D.tr

def lex : Scale hM X where
  le x y := D.le x y ∧ (D.le y x → J.le x y)
  defn := by intro _ _ _ _;repeat' first | apply D.defn | apply J.defn | code_rule
  total x y := by
    rcases D.total x y with e|e
    · by_cases t : D.le y x
      · exact (J.total x y).imp (fun a => ⟨e,fun _ => a⟩) (fun a => ⟨t,fun _ => a⟩)
      · exact .inl ⟨e,fun h => (t h).elim⟩
    by_cases t : D.le x y
    · exact (J.total x y).imp (fun a => ⟨t,fun _ => a⟩) (fun a => ⟨e,fun _ => a⟩)
    · exact .inr ⟨e,fun h => (t h).elim⟩
  tr := by
    rintro x y z ⟨a,b⟩ ⟨c,d⟩
    exact ⟨D.tr a c,fun e => J.tr (b (D.tr c e)) (d (D.tr e a))⟩

theorem lexWhole (a : Whole D.le) (b : Whole J.le) : Whole (D.lex J).le :=
  Well.change (a.combine D.defn b) (fun _ _ _ _ t => ⟨t.1,fun _ => t.2⟩)

theorem pullWhole (a : Whole D.le) {f : Obj hM X → Obj hM X} (d : Action f) :
    Whole (D.pull f d).le := a.map d

def natural (hM : Theory.Models M Z2) (X : Real M) : Scale hM X where
  le x y := below (read x) (succ (read y))
  defn := by intro _ _ _ _;code_solve
  total x y := by
    rcases below_trichotomy hM (read x) (read y) with e|e|e
    · exact .inl ((below_succ hM _ _).mpr (.inl e))
    · exact .inl ((below_succ hM _ _).mpr (.inr e))
    exact .inr ((below_succ hM _ _).mpr (.inl e))
  tr := by
    intro x y z a b
    rcases (below_succ hM _ _).mp a with e|e
    · exact below_trans hM e b
    · rw [e];exact b

theorem naturalWhole (hM : Theory.Models M Z2) (X : Real M) :
    Whole (natural hM X).le := by
  intro F _
  exact Word.numGood (hM := hM) (X := X) (p := get F) (by code_solve)

def names (hM : Theory.Models M Z2) (X : Real M) : Scale hM X where
  le x y := x = y ∨ Before x y
  defn := by intro _ _ _ _;code_solve
  total x y := by
    rcases Before.tri x y with e|e|e
    · exact .inl (.inr e)
    · exact .inl (.inl e)
    exact .inr (.inr e)
  tr := by
    rintro x y z (rfl|e) f
    · exact f
    rcases f with rfl|t
    · exact .inr e
    exact .inr (e.trans t)

theorem namesWhole (hM : Theory.Models M Z2) (X : Real M) : Whole (names hM X).le := by
  intro F _ b
  apply Before.noFall hM X F
  intro i
  have t := b i (succ i) (self_succ hM i)
  rcases Before.tri (row F i) (row F (succ i)) with e|e|e
  · exact (t (.inr e)).elim
  · exact (t (.inl e)).elim
  exact e

end Scale
end Inner

#print axioms Inner.Scale.lexWhole
#print axioms Inner.Scale.namesWhole

end IHMS2.Internal.Chart
