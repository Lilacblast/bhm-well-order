import IHMS2Z2.BM4ChartStampPositions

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

open OP Machine Inner Mirror
open Inner.Word Inner.Letter
namespace Arithmetic.Board
variable {X : Real M} {K : Tables} {w : Nat} (b : Board (model hM X) K w)
variable {i j k l n m x y z p q : Num M}
variable {f g : OrdType hM → Num M} {U V : OrdType hM → Obj hM X}
variable {P Q R A B : Obj hM X}

variable {h u : Nat} {D E Y Z : Obj hM X}


variable {d : 0 < w}

open Boundary

theorem sameWindow (h) : ∀ p q a x, b.ok (b.ops.track h p q a) →
    b.ops.length w (b.ops.point p x) = b.ops.length w (b.ops.point q x) := by
  have t : ∀ p q a x, b.code (K.ops.track h p q a) →
      K.ops.length w (K.ops.point p x) = K.ops.length w (K.ops.point q x) := by
    intro p q a x v
    rw [Ops.length,Ops.length,K.pointMass,K.pointMass,K.trackSpan (b.marked h p q a v)]
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 4 h
    (e.join.app Value.top.up.up.up (e.join.app Value.top.up.up Value.top.up))))
  exact (e.length w (e.point Value.top.up.up.up Value.top)).eq
    (e.length w (e.point Value.top.up.up Value.top))

def Usable (P : Obj hM X) := b.HasTape P ∧ b.O.stock (idOf P)

theorem usable (t : b.Geom h P) : b.Usable P := ⟨t.1,b.siteStock h _ t.2⟩

theorem useAt (t : b.Usable P) (x) : b.Usable (b.focus P x) := by
  refine ⟨b.atTape t.1 _,?_⟩
  rw [id_focus]
  exact b.pointStock _ _ t.2

theorem refocus (P : Obj hM X) (x y : Num M) :
    b.focus (b.focus P x) y = b.focus P y := by
  rw [focus,id_focus,tape_focus,focus]
  unfold Ops.point
  rw [b.fstJoin]

theorem focusSelf (P : Obj hM X) :
    b.focus P (b.O.root (idOf P)) = site (idOf P) (tape P) := by
  rw [focus,Ops.root,Ops.point,b.joinParts]

noncomputable def page (d : 0 < w) (h) (P : Obj hM X) :=
  note (b.print d h (tape P) (idOf P))

theorem pageDef (d : 0 < w) (h) : Action (b.page d h) := by
  intro _ _
  unfold page print tape idOf
  apply noteDef
  apply Tape.printDef
  · repeat' pair_rule
  apply b.lineDef
  repeat' pair_rule

theorem restoreAt (d : 0 < w) (p : b.Usable P) (q : b.Usable Q)
    (v : b.Chosen h P Q A) (m : b.OnSite h P x) :
    Same (cut w h A (b.page d h (b.focus Q x))) (b.page d h (b.focus P x)) := by
  obtain ⟨k,l,t,rfl⟩ := v
  have u := b.useAt p x
  have y := b.useAt q x
  apply b.echoPrinted d h (k:=k) _ _ u.2 y.2 u.1.2 y.1.2
  · rw [tape_focus,tape_focus];exact l.1
  · rw [tape_focus];exact l.cut q.1.1
  · rw [id_focus,id_focus]
    exact b.echoLaw d h _ _ _ _ t m
  rw [id_focus,id_focus]
  exact b.sameWindow _ _ _ _ _ t

end Arithmetic.Board
#print axioms Arithmetic.Board.sameWindow
#print axioms Arithmetic.Board.refocus
#print axioms Arithmetic.Board.pageDef
#print axioms Arithmetic.Board.restoreAt

end IHMS2.Internal.Chart
