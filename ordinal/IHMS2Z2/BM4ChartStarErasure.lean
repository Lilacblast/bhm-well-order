import IHMS2Z2.BM4ChartLocalConeTransfer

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

noncomputable def normalizeStar (x : Obj hM X) :=
  if kind x = succ (zero M) then stop hM X else x

theorem eraseAction : Action (@normalizeStar M hM X) := by
  intro _ _
  unfold normalizeStar kind
  repeat' first | apply SetExpr.branch | pair_rule

noncomputable def wash (A : Obj hM X) := mapItems normalizeStar A
noncomputable def note (A : Obj hM X) := short (wash A)

theorem washDef : Action (@wash M hM X) := by
  intro _ _
  unfold wash mapItems
  apply SetExpr.couple
  · repeat' pair_rule
  apply SetExpr.arrayOf
  repeat' first | apply eraseAction | apply itemDef | code_rule

theorem noteDef : Action (@note M hM X) := by
  intro W t
  apply shortDef
  apply washDef
  exact t

@[simp] theorem washLen (A : Obj hM X) : len (wash A) = len A :=
  len_mapItems ..

theorem washItem (A : Obj hM X) (i : Num M) :
    item (wash A) i = normalizeStar (item A i) := item_mapItems eraseAction _ _

@[simp] theorem washMark (s : Obj hM X) (n : Num M) :
    normalizeStar (mark s n) = mark s n := by
  rw [normalizeStar,mark,kind_field,if_neg (below_ne hM (self_succ hM _))]

@[simp] theorem washNum (hM : Theory.Models M Z2) (X : Real M) (n : Num M) :
    normalizeStar (num hM X n) = num hM X n := by
  rw [normalizeStar,num,kind_field,if_neg (Ne.symm (below_ne hM (self_succ hM _)))]

theorem rawNote (r : Raw A) : Same (note A) A := by
  have s : Same (wash A) A := by
    intro i
    rw [washLen,washItem]
    refine ⟨Iff.rfl,fun v => ?_⟩
    rcases r i v with ⟨s,n,e⟩|⟨n,e⟩
    · rw [e,washMark]
    rw [e,washNum]
  exact (s.clipBoth _ (hitTest _ _ _)).trans (rawShort r)

theorem starSep (p : Raw B) (v : below k (len B)) (x : Obj hM X) :
    let o := order hM X
    (o.le x (item B k) ↔ o.le (normalizeStar x) (item B k)) ∧
    (o.le (item B k) x ↔ o.le (item B k) (normalizeStar x)) := by
  dsimp only [normalizeStar]
  split
  · rename_i r
    rcases p _ v with ⟨s,n,e⟩|⟨n,e⟩
    · rw [e]
      have l : (order hM X).Lt (mark s n) x :=
        kindLT (by rw [r,mark,kind_field];exact self_succ hM _)
      have t := markStop s n
      exact ⟨iff_of_false l t,iff_of_true ((order hM X).ltToLe l) ((order hM X).ltToLe t)⟩
    rw [e]
    have l : (order hM X).Lt x (num hM X n) :=
      kindLT (by rw [r,num,kind_field];exact self_succ hM _)
    have t := stopNum hM X n
    exact ⟨iff_of_true ((order hM X).ltToLe l) ((order hM X).ltToLe t),iff_of_false l t⟩
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem separateNote (p : Raw B) (A : Obj hM X) :
    let o := lex (order hM X)
    (o.le A B ↔ o.le (note A) B) ∧ (o.le B A ↔ o.le B (note A)) := by
  have f (k) :
      (Pad (order hM X) k A B ↔ Pad (order hM X) k (wash A) B) ∧
      (Pad (order hM X) k B A ↔ Pad (order hM X) k B (wash A)) := by
    unfold Pad
    rw [washLen,washItem]
    by_cases t : below k (len B)
    · have d := starSep p t (item A k)
      rw [d.1,d.2]
      exact ⟨Iff.rfl,Iff.rfl⟩
    simp [t]
  have r := separate p (wash A)
  exact ⟨(congrLE _ _ (fun k _ => f k)).trans r.1,
    (congrLE _ _ (fun k _ => ⟨(f k).2,(f k).1⟩)).trans r.2⟩

end Boundary
end Inner
#print axioms Inner.Boundary.noteDef
#print axioms Inner.Boundary.rawNote
#print axioms Inner.Boundary.separateNote

end IHMS2.Internal.Chart
