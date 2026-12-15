import IHMS2Z2.BM4ChartNumberTables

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

open scoped Classical

theorem SetExpr.branch (d : Form X p) (s : SetExpr X U) (t : SetExpr X V) :
    SetExpr X (fun v => if p v then U v else V v) := by
  intro i f a b
  exact (((d.pull a).and (s a b)).or ((d.pull a).not.and (t a b))).congr fun v => by
    by_cases h : p (i v) <;> simp [h]

def Graph (f : Num M → Obj hM X) (T : Obj hM X) :=
  ∀ k, T.has k ↔ ∃ n i, k = pair n i ∧ (f n).has i

noncomputable def array (f : Num M → Obj hM X) : Obj hM X :=
  if a : ∃ T, Graph f T then a.choose else token hM X (zero M)

theorem arrayGraph {f : Num M → Obj hM X}
    (d : SetExpr X (fun v : OrdType hM => f (number v))) : Graph f (array f) := by
  have c : Closed hM X (fun k => ∃ n i, k = pair n i ∧ (f n).has i) := by
    unfold Closed
    apply Form.exN
    apply Form.exN
    apply Scheme.and
    · code_solve
    apply (d (f := fun v => number (snd v)) (input X).fst.snd (Var.number (input X).snd)).congr
    intro v
    exact Iff.rfl
  have a : ∃ T, Graph f T := c.make
  rw [array,dif_pos a]
  exact a.choose_spec

theorem arrayRow {f : Num M → Obj hM X}
    (d : SetExpr X (fun v : OrdType hM => f (number v))) (n : Num M) :
    row (array f) n = f n := by
  apply SetOf.ext
  intro k
  rw [row_has,arrayGraph d]
  constructor
  · rintro ⟨i,j,l,h⟩
    obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM l
    exact h
  exact fun a => ⟨n,k,rfl,a⟩

theorem SetExpr.arrayOf {f : OrdType hM → Num M → Obj hM X}
    (d : SetExpr X (fun v => f (fst v) (number (snd v)))) :
    SetExpr X (fun v => array (f v)) := by
  have e (v) : Graph (f v) (array (f v)) := by
    apply arrayGraph
    have r : SetExpr X (fun x => f (fst (pack v x)) (number (snd (pack v x)))) := d.pull ((param X v).pack (input X))
    simp only [first,second] at r
    exact @r
  apply SetExpr.ofMem
  apply Scheme.congr (p := fun v => ∃ n i, number (snd v) = pair n i ∧ (f (fst v) n).has i)
  · apply Form.exN
    apply Form.exN
    apply Scheme.and
    · code_solve
    apply (d (f := fun v => number (snd v)) ((input X).fst.fst.fst.pack (input X).fst.snd) (Var.number (input X).snd)).congr
    intro v
    simp
  exact fun v => (e _ _).symm

end Inner
#print axioms Inner.arrayRow
#print axioms Inner.SetExpr.arrayOf

end IHMS2.Internal.Chart
