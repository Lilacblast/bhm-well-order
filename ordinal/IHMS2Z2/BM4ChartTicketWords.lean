import IHMS2Z2.BM4ChartTicketReading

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

namespace Word

noncomputable def mapItems (f : Obj hM X → Obj hM X) (A : Obj hM X) :=
  couple (left A) (array (fun i => f (item A i)))

@[simp] theorem len_mapItems (f : Obj hM X → Obj hM X) (A : Obj hM X) :
    len (mapItems f A) = len A := by simp [mapItems,len]

theorem item_mapItems {f : Obj hM X → Obj hM X} (d : Action f) (A : Obj hM X) (i : Num M) :
    item (mapItems f A) i = f (item A i) := by
  rw [item,mapItems,right_couple]
  exact arrayRow (f := fun n => f (item A n)) (by apply d;apply itemDef <;> code_solve) i

theorem readAt (S J : Scale hM X) {f g : Obj hM X → Obj hM X} (d : Action f) (e : Action g)
    (v : ∀ i, below i (len A) → below i (len B) →
      (J.le (f (item A i)) (g (item B i)) ↔ S.le (item A i) (item B i))) (i : Num M) :
    Pad J i (mapItems f A) (mapItems g B) ↔ Pad S i A B := by
  rw [Pad,Pad,len_mapItems,len_mapItems,item_mapItems d,item_mapItems e]
  exact ⟨fun u l => ⟨(u l).1,(v _ l (u l).1).mp (u l).2⟩,
    fun u l => ⟨(u l).1,(v _ l (u l).1).mpr (u l).2⟩⟩

end Word

namespace Tape

noncomputable def printWord (P A : Obj hM X) := Word.mapItems (Letter.render P) A
def Typed (P A : Obj hM X) :=
  ∀ i, below i (Word.len A) → Letter.Fits P (Word.item A i)

theorem typedDef : Binary (@Typed M hM X) := by
  intro _ _ _ _
  unfold Typed
  repeat' first | apply Letter.fitsDef | apply Word.lenDef | apply Word.itemDef | code_rule

theorem printDef (d : SetExpr X U) (k : SetExpr X V) :
    SetExpr X (fun x => printWord (U x) (V x)) := by
  unfold printWord Word.mapItems
  apply SetExpr.couple
  · repeat' pair_rule
  apply SetExpr.arrayOf (f := fun x n => Letter.render (U x) (Word.item (V x) n))
  repeat' first | apply Letter.renderDef | apply Word.itemDef | code_rule

theorem renderAction (P : Obj hM X) : Action (Letter.render P) := by
  intro _ _
  apply Letter.renderDef <;> code_solve

@[simp] theorem size (P A : Obj hM X) : Word.len (printWord P A) = Word.len A :=
  Word.len_mapItems ..

theorem look (P A : Obj hM X) (i : Num M) :
    Word.item (printWord P A) i = Letter.render P (Word.item A i) :=
  Word.item_mapItems (renderAction P) A i

variable {P Q R : Obj hM X}

theorem reflect (p : Prefix P R) (q : Prefix Q R) (g : Good R) (u : Typed P A) (v : Typed Q B) :
    (Word.lex (Letter.order hM X)).le (printWord P A) (printWord Q B) ↔
    (Word.lex (Letter.localOrder hM X)).le A B := by
  apply Word.congrLE
  intro i _
  exact ⟨Word.readAt _ _ (renderAction P) (renderAction Q)
    (fun j h k => Letter.sign p q g (u j h) (v j k)) i,
    Word.readAt _ _ (renderAction Q) (renderAction P)
    (fun j h k => Letter.sign q p g (v j h) (u j k)) i⟩

end Tape
end Inner
#print axioms Inner.Tape.reflect
#print axioms Inner.Tape.printDef

end IHMS2.Internal.Chart
