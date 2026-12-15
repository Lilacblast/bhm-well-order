import IHMS2Z2.BM4ChartClipAbsorption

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

namespace Boundary
open scoped Classical
open Word

variable {S : Scale hM X} {e : Obj hM X}
variable {hit test : Num M → Obj hM X → Prop} {k l : Num M}

open Letter
variable {w h j : Nat} {a b P Q : Obj hM X}

open Mirror
def RowBelow (w : Nat) : Nat → Num M → Prop
  | 0, _ => False
  | j+1, k => RowBelow w j k ∨ ∃ i, k = Grid.pos w j i

theorem rowDef (w h : Nat) (u : NumExpr X f) :
    Form X (fun v => RowBelow w h (f v)) := by
  induction h with
  | zero => simp only [RowBelow];code_solve
  | succ j ih =>
    simp only [RowBelow]
    apply Scheme.or ih
    repeat' first | apply Grid.posDef | code_rule

theorem RowBelow.more (p : RowBelow w j n) (l : j ≤ h) : RowBelow w h n := by
  induction l with
  | refl => exact p
  | step _ ih => rw [RowBelow];exact .inl ih

theorem posRow (hM : Theory.Models M Z2) (c : TrueArithmetic M) {l : Nat} {i : Num M}
    (v : j < w) (u : l < w) (e : Grid.pos w j k = Grid.pos w l i) : j = l := by
  have a : ∀ i t : Num M, Grid.pos w j i = Grid.pos w l t → numeral M j = numeral M l := by
    apply Mirror.transfer (p := ∀ i t : Nat, i*w+j = t*w+l → j=l) c
    · unfold Grid.pos
      repeat' numeric_rule
    intro i t p
    have z := congrArg (· % w) p
    simpa [Nat.add_mod,Nat.mod_eq_of_lt v,Nat.mod_eq_of_lt u] using z
  have q := a k i e
  rcases Nat.lt_trichotomy j l with r|r|r
  · have y : below (numeral M j) (numeral M l) :=
      Mirror.transfer (p := j < l) c ((Mirror.Twin.lit _).lt (Mirror.Twin.lit _)) r
    exact (below_ne hM y q).elim
  · exact r
  have y : below (numeral M l) (numeral M j) :=
    Mirror.transfer (p := l < j) c ((Mirror.Twin.lit _).lt (Mirror.Twin.lit _)) r
  exact (below_ne hM y q.symm).elim

theorem rowIff (hM : Theory.Models M Z2) (c : Mirror.TrueArithmetic M) (v : j < w) (u : h ≤ w) (k : Num M) :
    RowBelow w h (Grid.pos w j k) ↔ j < h := by
  induction h with
  | zero => simp [RowBelow]
  | succ l ih =>
    rw [RowBelow,ih (Nat.le_of_succ_le u)]
    constructor
    · rintro (g|⟨i,e⟩)
      · omega
      have z : j = l := by
        exact posRow hM c v u e
      omega
    intro g
    by_cases p : j = l
    · subst j;exact .inr ⟨k,rfl⟩
    exact .inl (by omega)

def Hit (w h : Nat) (a : Obj hM X) (k : Num M) (x : Obj hM X) :=
  (order hM X).le x (stop hM X) ∧ (kind x = zero M →
    RowBelow w h k ∧ ¬ Before (left (name x)) a)

theorem hitDef (w h : Nat) (d : SetExpr X U) (p : NumExpr X f) (q : SetExpr X V) :
    Form X (fun v => Hit w h (U v) (f v) (V v)) := by
  unfold Hit kind name
  repeat' first | apply (order hM X).defn | apply rowDef | pair_rule

theorem hitTest (w h : Nat) (a : Obj hM X) : Invariant (Hit w h a) := by
  intro _ _ _ _
  apply hitDef <;> code_solve

theorem stopHit (w h : Nat) (a : Obj hM X) (k : Num M) : Hit w h a k (stop hM X) := by
  refine ⟨(order hM X).refl _,fun d => ?_⟩
  rw [stop,kind_field] at d
  exact (below_ne hM (self_succ hM _) d.symm).elim

theorem band (w h : Nat) (a : Obj hM X) :
    Band (order hM X) (stop hM X) (Hit w h a) := by
  refine ⟨fun _ _ d => d.1,stopHit w h a,?_⟩
  intro k x y hx l r
  refine ⟨r,fun z => ?_⟩
  have t := (describe _ _ _).mp l
  rw [z] at t
  have e := ((below_succ hM _ _).mp t.1).resolve_left (below_zero hM _)
  obtain ⟨f,g⟩ := hx.2 e
  rw [e] at t
  have u := (t.2 (self_succ hM _)).1.1
  refine ⟨f,fun b => g ?_⟩
  rcases u with u|u
  · exact u.symm ▸ b
  exact u.trans b

theorem more (v : j ≤ h) (u : a = b ∨ Before a b) :
    ∀ i x, Hit w j b i x → Hit w h a i x := by
  intro i x l
  refine ⟨l.1,fun p => ⟨(l.2 p).1.more v,fun t => (l.2 p).2 ?_⟩⟩
  rcases u with rfl|d
  · exact t
  exact t.trans d

theorem markHit (w h : Nat) (a s : Obj hM X) (k n : Num M) :
    Hit w h a k (mark s n) ↔ RowBelow w h k ∧ ¬Before (left s) a := by
  have f := (order hM X).ltToLe (markStop s n)
  unfold Hit
  rw [and_iff_right f,mark,kind_field,name_field]
  exact ⟨fun p => p rfl,fun p _ => p⟩

theorem numSafe (w h : Nat) (a : Obj hM X) (k n : Num M) :
    ¬Hit w h a k (num hM X n) := fun u => stopNum hM X n u.1

end Boundary
end Inner
#print axioms Inner.Boundary.band
#print axioms Inner.Boundary.rowIff

end IHMS2.Internal.Chart
