import IHMS2Z2.BM4ChartArithmetic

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

theorem input (X : Real M) : Var (hM := hM) X (fun x => x) := Arg.input _
theorem param (X : Real M) (a : OrdType hM) : Var X (fun _ => a) := Arg.const _ _

theorem Var.numbers (s : Var X i) : Form X (fun v => ∃ n, i v = natO hM n) := by
  apply (s.query s 0).congr
  intro v
  simp [Arithmetic]

noncomputable def number (x : OrdType hM) : Num M := by
  classical
  exact if h : ∃ n, x = natO hM n then Classical.choose h else zero M

@[simp] theorem number_nat (n : Num M) : number (natO hM n) = n := by
  have h : ∃ i, natO hM n = natO hM i := ⟨_,rfl⟩
  unfold number
  rw [dif_pos h]
  exact (nat_inj (Classical.choose_spec h)).symm

theorem number_eq (x y : OrdType hM) :
    y = natO hM (number x) ↔
      ((∃ n, x = natO hM n) ∧ y = x) ∨ ((¬∃ n, x = natO hM n) ∧ y = natO hM (zero M)) := by
  unfold number
  split
  next h => simp only [h,true_and,not_true,false_and,or_false,←Classical.choose_spec h]
  next h => simp [h]

/-- Uniform graph test after substitution of any packed environment. -/
def NumExpr (X : Real M) (f : OrdType hM → Num M) :=
  ∀ {i j}, Var X i → Var X j → Form X (fun v => j v = natO hM (f (i v)))

theorem NumExpr.const (X : Real M) (n : Num M) : NumExpr (hM := hM) X (fun _ => n) :=
  fun _ j => j.eq (param X (natO hM n))

theorem Var.comp (u : Var X i) (c : Var X j) : Var X (fun v => i (j v)) := by
  obtain ⟨K,p,t⟩ := u.code
  obtain ⟨L,q,w⟩ := c.code
  refine ⟨?_,_,p.and q,?_⟩
  · intro B x r
    exact u.defined (x := fun v => j (x v)) (c.defined (x := x) r)
  rintro P cut C h ⟨k,l⟩
  obtain ⟨m,j,y⟩ := t h k
  obtain ⟨n,g,z⟩ := w h l
  exact ⟨_,g.follow j (defs _),fun r => y (z r)⟩

theorem NumExpr.pull (s : NumExpr X f) (u : Var X i) : NumExpr X (fun v => f (i v)) :=
  fun c d => s (u.comp c) d

theorem NumExpr.decode (X : Real M) : NumExpr (hM := hM) X number := by
  intro a b s t
  have r := s.numbers
  apply ((r.and (t.eq s)).or (r.not.and (t.eq (param X (natO hM (zero M)))))).congr
  exact fun _ => (number_eq _ _).symm

theorem Var.number (s : Var X i) : NumExpr X (fun v => Inner.number (i v)) :=
  NumExpr.pull (NumExpr.decode X) s

theorem Form.exN {F : OrdType hM → Num M → Prop}
    (s : Form X (fun v => F (fst v) (number (snd v)))) :
    Form X (fun x => ∃ n, F x n) := by
  apply (Scheme.existsO (F := fun x y => F x (number y)) s).congr
  intro x
  exact ⟨fun ⟨_,u⟩ => ⟨_,u⟩,fun ⟨n,r⟩ => ⟨natO hM n,by rwa [number_nat]⟩⟩

theorem Form.allN {F : OrdType hM → Num M → Prop}
    (s : Form X (fun v => F (fst v) (number (snd v)))) :
    Form X (fun x => ∀ n, F x n) := by
  apply (Scheme.allO (F := fun x y => F x (number y)) s).congr
  intro x
  exact ⟨fun u n => by simpa using u (natO hM n),fun u _ => u _⟩

end Inner
#print axioms Inner.Form.allN

end IHMS2.Internal.Chart
