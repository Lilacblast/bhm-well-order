import IHMS2Z2.BM4ChartRelations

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

variable {f g : OrdType hM → OrdType hM}

/-- The last mode is a parameterized primitive oracle. -/
def Base (A : Rel hM) (p x y : OrdType hM) :=
  (fst p = tag hM 0 ∧ x = y) ∨
  (fst p = tag hM 1 ∧ fst x = y) ∨
  (fst p = tag hM 2 ∧ snd x = y) ∨
  (fst p = tag hM 3 ∧ snd p = y) ∨
  (fst p = tag hM 4 ∧ ol x y) ∨
  (fst p = tag hM 5 ∧ A (snd p) x y)

theorem baseDef (d : PredOOO A) : PredOOO (Base A) := by
  intro B p x y a b c
  unfold Base
  repeat' first | apply PredOOO.use d | chart_expr

theorem baseStable (u : Stable A) : Stable (Base A) := by
  intro P q C h p x y p' x' y' i j k
  unfold Base
  have s := h.left i
  rw [h.tagTest s 0,h.tagTest s 1,h.tagTest s 2,h.tagTest s 3,h.tagTest s 4,h.tagTest s 5,
    h.toCollapse.eq j k,h.toCollapse.eq (h.left j) k,h.toCollapse.eq (h.right j) k,
    h.toCollapse.eq (h.right i) k,h.lt j k,u h (h.right i) j k]

theorem On.basic (d : PredOOO A) (n : Nat) (c : OrdType hM) :
    On (Base A) cut (Base A (pack (tag hM n) c)) := On.atom (baseDef d) _

theorem On.id (d : PredOOO A) : On (Base A) cut (fun x y => x = y) := by
  apply (On.basic d 0 cut).change
  intro x _ y _
  simp [Base]

theorem On.left (d : PredOOO A) : On (Base A) cut (fun x y => fst x = y) := by
  apply (On.basic d 1 cut).change
  intro x _ y _
  simp [Base]

theorem On.right (d : PredOOO A) : On (Base A) cut (fun x y => snd x = y) := by
  apply (On.basic d 2 cut).change
  intro x _ y _
  simp [Base]

theorem On.const (d : PredOOO A) (c : OrdType hM) : On (Base A) cut (fun _ y => c = y) := by
  apply (On.basic d 3 c).change
  intro x _ y _
  simp [Base]

theorem On.lt (d : PredOOO A) : On (Base A) cut ol := by
  apply (On.basic d 4 cut).change
  intro x _ y _
  simp [Base]

theorem On.extra (d : PredOOO A) (c : OrdType hM) : On (Base A) cut (A c) := by
  apply (On.basic d 5 c).change
  intro x _ y _
  simp [Base]

theorem On.all (d : PredOOO A) : On (Base A) cut (fun _ _ => True) := by
  have l : On (Base A) cut Eq := On.id d
  have a : PredOOO (Base A) := baseDef d
  apply (On.not a (On.and a l (On.not a l))).change
  intro x _ y _
  simp

structure Computes (A : Rel hM) (cut : OrdType hM) (f : OrdType hM → OrdType hM) : Prop where
  graph : On A cut (fun x y => f x = y)
  bound : ∀ {x}, ol x cut → ol (f x) cut

theorem Computes.pull (a : Computes A cut f) (d : PredOOO A) (s : On A cut p) :
    On A cut (fun x y => p (f x) y) := by
  apply (On.comp d a.graph s).change
  intro x k y _
  exact ⟨fun ⟨_,_,e,l⟩ => e.symm ▸ l,fun h => ⟨_,a.bound k,rfl,h⟩⟩

theorem Computes.apply₂ (a : Computes A cut f) (b : Computes A cut g)
    (d : PredOOO A) (s : On A cut p) (total : On A cut (fun _ _ => True)) :
    On A cut (fun x _ => p (f x) (g x)) := by
  apply (On.comp d (On.and d (a.pull d s) b.graph)
    total).change
  intro x k y _
  exact ⟨fun ⟨_,_,⟨l,e⟩,_⟩ => e.symm ▸ l,fun h => ⟨_,b.bound k,⟨h,rfl⟩,trivial⟩⟩

end Machine
#print axioms Machine.baseStable

end IHMS2.Internal.Chart
