import IHMS2Z2.BM4ChartRankBoundaries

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

noncomputable def cut (w h : Nat) (a A : Obj hM X) :=
  clip (stop hM X) (Hit w h a) A

noncomputable def short (A : Obj hM X) := cut 0 0 (stop hM X) A

theorem cutSizeDef (w h : Nat) (p : SetExpr X U) (q : SetExpr X V) :
    NumExpr X (fun v => size (Hit w h (U v)) (V v)) := by
  apply NumExpr.ofGraph
  apply Scheme.congr (p := fun v => EndAt (Hit w h (U (fst v))) (V (fst v)) (number (snd v)))
  · unfold EndAt Visible Clear
    repeat' first | apply hitDef | apply lenDef | apply itemDef | code_rule
  exact fun _ => (endIff (hitTest _ _ _) _ _).symm

theorem cutDef (w h : Nat) (p : SetExpr X U) (q : SetExpr X V) :
    SetExpr X (fun v => cut w h (U v) (V v)) := by
  unfold cut clip
  apply SetExpr.couple
  · repeat' first | apply cutSizeDef | code_rule
  apply SetExpr.arrayOf (f := fun v i => output (stop hM X) (Hit w h (U v)) i (item (V v) i))
  unfold output
  repeat' first | apply SetExpr.branch | apply hitDef | apply itemDef | code_rule

theorem shortDef : Action (@short M hM X) := by
  intro _ _
  apply cutDef <;> code_solve

theorem normal (A : Obj hM X) : Terminal (order hM X) (stop hM X) (short A) :=
  (band ..).terminal (hitTest _ _ _) _

theorem cutMono (w h : Nat) (a : Obj hM X) (l : (lex (order hM X)).le A B) :
    (lex (order hM X)).le (cut w h a A) (cut w h a B) :=
  (band ..).monotone (hitTest _ _ _) l

theorem cutUp (w h : Nat) (a : Obj hM X) (t : Terminal (order hM X) (stop hM X) A) :
    (lex (order hM X)).le A (cut w h a A) :=
  (band ..).extensive (hitTest _ _ _) t

theorem cuts (l : j ≤ h) (t : a = b ∨ Before a b) (A : Obj hM X) :
    Same (cut w h a (cut w j b A)) (cut w h a A) :=
  absorb _ (hitTest _ _ _) (hitTest _ _ _) (stopHit _ _ _) (more l t) _

theorem cutsShort (w h : Nat) (a A : Obj hM X) :
    Same (cut w h a (short A)) (cut w h a A) := by
  apply absorb (stop hM X) (hitTest w h a) (hitTest 0 0 (stop hM X)) (stopHit _ _ _)
  intro i x t
  exact ⟨t.1,fun p => False.elim (by simpa [RowBelow] using (t.2 p).1)⟩

def Restores (w h : Nat) (a A B : Obj hM X) :=
  Same (cut w h a (short B)) (short A)

theorem restoresDef (w h : Nat) (d : SetExpr X U) (s : SetExpr X V) (t : SetExpr X W) :
    Form X (fun v => Restores w h (U v) (V v) (W v)) := by
  unfold Restores
  repeat' first | apply sameDef | apply cutDef | apply shortDef | code_rule

theorem Restores.comp (p : Restores w h a A B) (q : Restores w j b B C)
    (l : j ≤ h) (t : a = b ∨ Before a b) : Restores w h a A C :=
  (cuts (w := w) l t (short C)).symm.trans
    ((Same.clipBoth q _ (hitTest _ _ _)).trans p)

theorem Restores.compare (p : Restores w h a A B) (q : Restores w h a C D)
    (l : (lex (order hM X)).le (short B) (short D)) :
    (lex (order hM X)).le (short A) (short C) :=
  (lex (order hM X)).tr (Same.le (Same.symm p) _)
    ((lex (order hM X)).tr (cutMono w h a l) (Same.le q _))

end Boundary
end Inner
#print axioms Inner.Boundary.cutDef
#print axioms Inner.Boundary.Restores.comp
#print axioms Inner.Boundary.Restores.compare

end IHMS2.Internal.Chart
