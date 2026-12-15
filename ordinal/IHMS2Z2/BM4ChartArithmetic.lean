import IHMS2Z2.BM4ChartComprehension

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

abbrev plus (n m : Num M) := DiagramPairing.add n m
abbrev times (n m : Num M) : Num M := M.funcInterp .mul (.cons n (.cons m .nil))

theorem T.plus {n m : Val M B → Num M} (a : T n) (b : T m) :
    T (fun v => Chart.plus (n v) (m v)) := by
  obtain ⟨_,e,k,l,c,d⟩ := a.two b
  refine ⟨_,e,Term.app (σ := sig) Func.add (.cons k (.cons l .nil)),fun v => ?_⟩
  dsimp only
  rw [←c v,←d v]
  rfl

theorem T.times {n m : Val M B → Num M} (a : T n) (b : T m) :
    T (fun v => Chart.times (n v) (m v)) := by
  obtain ⟨_,e,k,l,c,d⟩ := a.two b
  refine ⟨_,e,Term.app (σ := sig) Func.mul (.cons k (.cons l .nil)),fun v => ?_⟩
  dsimp only
  rw [←c v,←d v]
  rfl

namespace Inner

def Arithmetic (hM : Theory.Models M Z2) (X : Real M) (t a b : OrdType hM) :=
  (t = tag hM 0 ∧ ∃ i, a = natO hM i) ∨
  (t = tag hM 1 ∧ ∃ i, a = natO hM i ∧ member i X) ∨
  (t = tag hM 2 ∧ ∃ i, a = natO hM i ∧ b = natO hM (succ i)) ∨
  (∃ i j, a = pack (natO hM i) (natO hM j) ∧
   ((t = tag hM 3 ∧ b = natO hM (plus i j)) ∨
    (t = tag hM 4 ∧ b = natO hM (times i j)) ∨
    (t = tag hM 5 ∧ b = natO hM (pair i j))))

theorem arithmeticDef (hM : Theory.Models M Z2) (X : Real M) : PredOOO (Arithmetic hM X) := by
  intro B t a b g r w
  unfold Arithmetic
  repeat' first | apply R.eq | apply T.plus | apply T.times | chart_expr

theorem arithmeticStable (hM : Theory.Models M Z2) (X : Real M) :
    Stable (Arithmetic hM X) := by
  intro P q C h t x y u a b i j k
  have e (n) := h.toCollapse.eq j (h.num n)
  have v (n) := h.toCollapse.eq k (h.num n)
  have r (n m) := h.toCollapse.eq j (h.mkPair (h.num n) (h.num m))
  simp only [Arithmetic,h.tagTest i,e,v,r]

instance : Oracle (Arithmetic hM X) := ⟨arithmeticDef hM X,arithmeticStable hM X⟩

abbrev Form (X : Real M) (p : OrdType hM → Prop) := Scheme (Arithmetic hM X) p
abbrev Var (X : Real M) (f : OrdType hM → OrdType hM) := Arg (Arithmetic hM X) f
abbrev bit (X : Real M) (x : OrdType hM) (n : Num M) := Bit (Base (Arithmetic hM X)) x n

theorem pair_inj {i j n m : Num M} :
    pack (natO hM i) (natO hM j) = pack (natO hM n) (natO hM m) ↔ i = n ∧ j = m := by
  rw [pack_eq]
  exact ⟨fun h => ⟨nat_inj h.1,nat_inj h.2⟩,by rintro ⟨rfl,rfl⟩;exact ⟨rfl,rfl⟩⟩

theorem nequiv {m n : Num M} : natO hM m = natO hM n ↔ m = n :=
  ⟨nat_inj,fun e => e ▸ rfl⟩

end Inner
#print axioms Inner.arithmeticDef
#print axioms Inner.arithmeticStable

end IHMS2.Internal.Chart
