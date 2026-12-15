import IHMS2Z2.BM4ChartErasedFields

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

variable {a : Obj hM X}


open Inner.View (Local)
variable {F G : Obj hM X}


def Signed (h : Nat) (P : Obj hM X) (i : Num M) :=
  b.O.flag (idOf P) (b.O.lit h) (b.O.root (idOf P)) = succ i

def Pool (d : 0 < w) (h : Nat) (P : Obj hM X) :=
  (b.registry d).Level h P ∧ ∃ i, b.Signed (h+1) P i ∧
    ∀ A, b.Bare (h+1) P A →
      Stamp.Book (b.LE d) ((b.registry d).Family h) (Tape.slot (tape P) i) A

theorem signedEq (l : h < w) (p : b.Geom h P) (e : (b.colors d).tag P = (b.colors d).tag Q)
    (s : b.Signed h P i) (t : b.Signed h Q j) :
    Tape.slot (tape P) i = Tape.slot (tape Q) j ∧
    b.O.load (idOf P) (b.O.lit h) (b.O.root (idOf P)) =
      b.O.load (idOf Q) (b.O.lit h) (b.O.root (idOf Q)) := by
  have u : below (numeral M h) (numeral M w) :=
    transfer (p:=h < w) b.ambientArithmetic ((Twin.lit _).lt (Twin.lit _)) l
  have z := ((tie ..).mp (b.rootTie p e u)).2
  rw [b.ticketHere d l s,b.ticketHere d l t,mark,mark,name_field,name_field,
    payload_field,payload_field] at z
  exact z

theorem poolReflect (l : h+1 < w) (p : b.Pool d h P) (q : b.Pool d h Q)
    (e : (b.colors d).tag P = (b.colors d).tag Q)
    (a : b.Bare (h+1) P A) (c : b.Bare (h+1) Q B) :
    b.LE d A B → b.LE d P Q := by
  obtain ⟨g,i,s,_⟩ := p
  obtain ⟨_,j,t,_⟩ := q
  have r := b.signedEq l g.1 e s t
  apply (Word.congrLE (A:=b.value d A) (B:=b.value d B)
    (C:=b.value d P) (D:=b.value d Q) (order hM X) (order hM X) ?_).mp
  intro n _
  unfold Pad
  rw [b.bareSize d a,b.bareSize d c]
  by_cases v : n = numeral M (h+1)
  · subst n
    rw [b.bareHere d l a,b.bareHere d l c,b.ticketHere d l s,b.ticketHere d l t,r.1,r.2]
    have eq (J L : Obj hM X) (a c : Prop) :
        (a → c ∧ (order hM X).le J J) ↔ (a → c ∧ (order hM X).le L L) :=
      ⟨fun f u => ⟨(f u).1,(order hM X).refl _⟩,fun f u => ⟨(f u).1,(order hM X).refl _⟩⟩
    exact ⟨eq ..,eq ..⟩
  rw [b.bareOff d a v,b.bareOff d c v]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem poolWell (d : 0 < w) (l : h+1 < w) : Inner.Well (b.LE d) (b.Pool d h) := by
  apply (b.colors d).merge (b.drops d _)
  intro k F m bad
  obtain ⟨G,u⟩ := chooseAll (P:=fun i R => b.Bare (h+1) (row F i) R)
    (by intro _ _ _ _; apply b.bareDef <;> code_solve)
    (fun i => by
      obtain ⟨q,t⟩ := b.eraseExists (h+1) (idOf (M:=M) (row F i))
      exact ⟨site q (tape (row F i)),tape_site ..,by rw [idOf_site];exact t⟩)
  have z (i j) := (m i).2.trans (m j).2.symm
  obtain ⟨g,i,s,_⟩ := (m (zero M)).1
  apply Stamp.bookWell (E:=b.LE d) (H:=(b.registry d).Family h)
    (Tape.slot (tape (row F (zero M))) i) G
  · intro n
    obtain ⟨_,j,t,v⟩ := (m n).1
    rw [(b.signedEq l g.1 (z _ n) s t).1]
    exact v _ (u n)
  exact fun i j a e => bad i j a (b.poolReflect l (m i).1 (m j).1 (z i j) (u i) (u j) e)

end Arithmetic.Board
#print axioms Arithmetic.Board.signedEq
#print axioms Arithmetic.Board.poolReflect
#print axioms Arithmetic.Board.poolWell

end IHMS2.Internal.Chart
