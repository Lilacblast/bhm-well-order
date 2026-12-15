import IHMS2Z2.BM4ChartAbsoluteness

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

open OP
variable {E D' : OrdType hM → OrdType hM → OrdType hM → Prop}

namespace Machine
open Ledger
variable {A : Rel hM}

variable {cut : OrdType hM} {p r s : OrdType hM → OrdType hM → Prop}

/-- A binary relation agrees with one program on the full square below cut. -/
def On (A : Rel hM) (cut : OrdType hM) (p : OrdType hM → OrdType hM → Prop) :=
  ∃ i, ∀ x, ol x cut → ∀ y, ol y cut → (Eval A i x y ↔ p x y)

theorem program (d : PredOOO A) (cut : OrdType hM) (i : Nat) (k p q : OrdType hM) :
    On A cut (Body A (Eval A) (tag hM i) k p q) := by
  let m := pack k (pack p q)
  obtain ⟨u,g,j⟩ := joint cut m
  let w := pack u m
  let c := pack (tag hM i) w
  have l : ol cut c := (g.right (link u m).left).right (link _ _).right
  have t : ol m c := (j.right (link u m).left).right (link _ _).right
  have a := t.left (link k _).left
  have b := t.left (link k _).right
  have e := b.left (link p q).left
  have f := b.left (link p q).right
  refine ⟨c,?_⟩
  intro x s y v
  rw [eqn d]
  unfold Step
  have lhs := s.trans l
  have rhs := v.trans l
  simp only [c,w,m,first,second,Gate,and_iff_right (show ol x c ∧ ol y c from ⟨lhs,rhs⟩),
    and_iff_right a,and_iff_right e,and_iff_right f]

theorem On.change (s : On A cut p) (h : ∀ x, ol x cut → ∀ y, ol y cut → (p x y ↔ r x y)) :
    On A cut r := by
  obtain ⟨i,d⟩ := s
  exact ⟨i,fun x a y b => (d x a y b).trans (h x a y b)⟩

theorem On.atom (d : PredOOO A) (p : OrdType hM) : On A cut (A p) := by
  apply (program d cut 0 p p p).change
  intro x _ y _
  simp [Body]

theorem On.bit (d : PredOOO A) : On A cut (fun x y => Eval A x y y) := by
  apply (program d cut 5 cut cut cut).change
  intro x _ y _
  simp [Body]

theorem On.not (d : PredOOO A) (s : On A cut p) : On A cut (fun x y => ¬p x y) := by
  obtain ⟨i,g⟩ := s
  apply (program d cut 1 cut i i).change
  intro x a y b
  simp [Body,g x a y b]

theorem On.and (d : PredOOO A) (s : On A cut p) (t : On A cut r) :
    On A cut (fun x y => p x y ∧ r x y) := by
  obtain ⟨i,g⟩ := s
  obtain ⟨j,h⟩ := t
  apply (program d cut 2 cut i j).change
  intro x a y b
  simp [Body,g x a y b,h x a y b]

theorem On.rev (d : PredOOO A) (s : On A cut p) : On A cut (fun x y => p y x) := by
  obtain ⟨i,g⟩ := s
  apply (program d cut 3 cut i i).change
  intro x a y b
  simp [Body,g y b x a]

theorem On.comp (d : PredOOO A) (s : On A cut p) (t : On A cut r) :
    On A cut (fun x y => ∃ z, ol z cut ∧ p x z ∧ r z y) := by
  obtain ⟨i,g⟩ := s
  obtain ⟨j,h⟩ := t
  apply (program d cut 4 cut i j).change
  intro x a y b
  simp only [Body,tag_eq,show (4:Nat) ≠ 0 by decide,show (4:Nat) ≠ 1 by decide,
    show (4:Nat) ≠ 2 by decide,show (4:Nat) ≠ 3 by decide,show (4:Nat) ≠ 5 by decide,
    false_and,true_and,false_or,or_false]
  exact ⟨fun ⟨z,c,e,f⟩ => ⟨z,c,(g x a z c).mp e,(h z c y b).mp f⟩,
    fun ⟨z,c,e,f⟩ => ⟨z,c,(g x a z c).mpr e,(h z c y b).mpr f⟩⟩

end Machine

#print axioms Machine.On.comp

end IHMS2.Internal.Chart
