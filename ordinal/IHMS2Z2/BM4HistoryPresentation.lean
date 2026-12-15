import Z2BM4.Converse.CertifiedPresentationPrimitive
import Mathlib.Computability.Primrec.List

namespace IHMS2.History

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT numberQuantifiers)

abbrev numeral {B F : SortContext sig} : Nat → NT B F
  | 0 => .app (σ := sig) Func.zero .nil
  | n+1 => .app (σ := sig) Func.succ (.cons (numeral n) .nil)

theorem numeral_eval {B F} (η : Env fullModel B F) (n : Nat) :
    (numeral n).eval η = (n : Nat) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

abbrev numB {B F : SortContext sig} (v : Variable B N) : NT B F := .bvar v
abbrev numF {B F : SortContext sig} (v : Variable F N) : NT B F := .fvar v

open Primrec

def Presents (r : Binary) (R : Nat → Nat → Prop) : Prop :=
  numberQuantifiers r = true ∧ ∀ i j : Nat, Rel (M := fullModel) r i j ↔ R i j

theorem presentsBool {f : Nat → Nat → Bool} (h : Primrec₂ f) :
    ∃ r : Binary, Presents r (fun x y => f x y = true) := by
  let c := fun n : Nat => (f n.unpair.1 n.unpair.2).toNat
  have hc : Nat.Primrec c := by
    apply Primrec.nat_iff.mp
    exact ((dom_bool Bool.toNat).comp (h.comp (fst.comp unpair) (snd.comp unpair))).of_eq
      (fun _ => rfl)
  obtain ⟨g,u⟩ := Primitive.ofPrimrec hc
  let r : Binary := .existsE N <| .conj (Primitive.paired (numF .here)
    (numF (.there .here)) (numB .here)) (at₂ g (numB .here) (numeral 1))
  refine ⟨r,?_,?_⟩
  · have pure {B F} (a b : NT B F) : numberQuantifiers (at₂ g a b) = true :=
      (nq_subst _ _).trans u.1
    change numberQuantifiers (at₂ g _ _) = true
    exact pure ..
  intro i j
  simp only [CertifiedPresentation.Rel,r,Formula.satisfies,Primitive.paired_read,at₂_read]
  change (∃ w : Nat, Nat.pair i j = w ∧ Rel (M := fullModel) g w 1) ↔ _
  simp [u.2,c]

def lookup (n : Nat) : Nat :=
  ((Encodable.decode (α := List Nat) n.unpair.1).getD [])[n.unpair.2]?.getD 0

theorem lookupPR : Nat.Primrec lookup := by
  have a : Primrec (fun n : Nat => (Encodable.decode (α := List Nat) n.unpair.1).getD []) :=
    option_getD.comp (Primrec.decode.comp (Primrec.fst.comp unpair)) (const [])
  apply Primrec.nat_iff.mp
  exact option_getD.comp (list_getElem?.comp a (Primrec.snd.comp unpair)) (const 0)

theorem storePrefix (f : Nat → Nat) (n : Nat) :
    ∃ c : Nat, ∀ i, i ≤ n → lookup (Nat.pair c i) = f i := by
  refine ⟨Encodable.encode ((List.range (n+1)).map f),?_⟩
  intro i a
  simp [lookup,List.getElem?_range (Nat.lt_succ_of_le a)]

end IHMS2.History
