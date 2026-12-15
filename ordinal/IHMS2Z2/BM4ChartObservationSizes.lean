import IHMS2Z2.BM4ChartObservationPoints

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
local notation "Ω" => lex (order hM X)

open DiagramColumns (below_succ)

theorem returnApart (r : b.ReturnStep d h P Q) (l : b.LE d P Q) : ¬b.LE d Q P := by
  intro a
  have u := (b.returnShorter r).2
  rw [←b.valueLength d,←b.valueLength d] at u
  exact below_irrefl hM _ (Word.toEq _ ⟨l,a⟩ _ u).1

theorem colLength (d : 0 < w) (g : b.Geom h P) (v : b.Visit h P y) (t : b.Portion h P y x) :
    below (len (b.atCol d h P x)) (succ (b.O.length w (idOf P))) := by
  have m : below (len (b.atCol d h P x))
      (succ (len (wash (b.print d h (tape (b.focus P x)) (idOf (b.focus P x)))))) :=
    Boundary.length _ (hitTest 0 0 (stop hM X)) _
  rw [washLen,print,Tape.size,b.lineLen,b.id_focus] at m
  have z := b.portionSite v t
  rcases b.onLimit _ z.2.1 with a|e
  · exact below_trans hM m (succ_mono (hM:=hM) (b.measureDrop h _ x g.2 z a).2)
  rw [←e,Ops.point,Ops.root,b.joinParts] at m
  rw [←e];exact m

include b in
theorem lengthCap : ∀ i j : Num M, below i (succ j) →
    below (times i (numeral M w)) (succ (times j (numeral M w))) := by
  apply transfer (p := ∀ i j : Nat, i < Nat.succ j → i*w < Nat.succ (j*w)) b.ambientArithmetic
  · repeat' numeric_rule
  exact fun _ _ e => Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ e))

theorem smallObservations (d : 0 < w) (h) (C : Obj hM X → Prop)
    (g : ∀ P, C P → b.Geom (h+1) P) (n) :
    Inner.Well (Ω).le ((b.observe d h).AtMass C n) := by
  intro F t
  apply Word.bound _ (Letter.bounded hM X) (times n (numeral M w)) F
  intro i
  obtain ⟨P,p,l,e⟩ := t i
  have k : below (b.O.length w (idOf P)) (succ (times n (numeral M w))) := by
    rw [Ops.length,b.litAmbient]
    exact b.lengthCap _ _ l
  rcases e with u|⟨A,⟨y,v,q⟩,f⟩
  · change row F i = b.value d P at u
    rw [u,b.valueLength]
    exact k
  have f' : b.Occurs d (h+1) P y (row F i) := by
    rcases f with l|l
    · rw [l];exact q.1.1
    rw [l,q.1.2.2]
    exact ⟨_,.inr (.inl rfl),rfl⟩
  obtain ⟨x,a,r⟩ := f'
  have m := b.colLength d (g P p) v a
  rw [←r]
  rcases (below_succ hM _ _).mp m with l|l
  · exact below_trans hM l k
  rw [l];exact k

end Arithmetic.Board
#print axioms Arithmetic.Board.returnApart
#print axioms Arithmetic.Board.colLength
#print axioms Arithmetic.Board.smallObservations

end IHMS2.Internal.Chart
