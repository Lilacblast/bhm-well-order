import IHMS2Z2.BM4ChartNoNew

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


theorem bareDef (h : Nat) : Binary (b.Bare h) := by
  intro U V _ _
  unfold Bare tape idOf
  apply Scheme.and
  · repeat' pair_rule
  apply Rel2.form (u:=fun v => read (left (U v))) (v:=fun v => read (left (V v)))
    (s:=b.O.bare h) (b.link.bare h) <;> repeat' pair_rule

theorem bareSize (d : 0 < w) (u : b.Bare h P A) :
    len (b.value d A) = len (b.value d P) := by
  rw [b.valueLength,b.valueLength,Ops.length,Ops.length,Ops.mass,Ops.mass,Ops.span,Ops.span,
    u.2.1.1,u.2.1.2.1]

theorem bareOff (d : 0 < w) (u : b.Bare h P A) (v : n ≠ numeral M h) :
    item (b.value d A) n = item (b.value d P) n := by
  obtain ⟨j,l,i,rfl⟩ := b.splitPos d n
  rw [value,value,print,print,Tape.look,Tape.look,u.1]
  apply congrArg
  apply b.equalDigit d l
  rw [←u.2.1.2.1]
  by_cases t : j = h
  · subst j
    apply u.2.2.2.2
    intro z
    have r := DiagramPairing.add_left_injective hM (z.trans (b.addZero _).symm)
    exact v (by rw [r,b.posZero])
  exact (u.2.1.2.2 _ _ (by
    rcases Nat.lt_or_gt_of_ne t with a|a
    · exact b.lit_ne a
    exact Ne.symm (b.lit_ne a))).symm

theorem bareHere (d : 0 < w) (l : h < w) (u : b.Bare h P A) :
    item (b.value d A) (numeral M h) =
      num hM X (b.O.load (idOf P) (b.O.lit h) (b.O.root (idOf P))) := by
  have r := u.2.2.2.1
  rw [u.2.1.2.1] at r
  have z : b.BaseNum h A := by
    rw [BaseNum,Ops.plain,Ops.flag,r,b.fstJoin]
  rw [←b.posZero w h,value,print,Tape.look,b.plainBase d l z,numRender,Ops.load,r,b.sndJoin,u.2.1.2.1]

theorem ticketHere (d : 0 < w) (l : h < w)
    (e : b.O.flag (idOf P) (b.O.lit h) (b.O.root (idOf P)) = succ i) :
    item (b.value d P) (numeral M h) =
      mark (Tape.slot (tape P) i) (b.O.load (idOf P) (b.O.lit h) (b.O.root (idOf P))) := by
  have z := b.markDigit d l (p:=idOf P) (i:=zero M) (n:=i) (by rw [b.addZero];exact e)
  rw [b.posZero,b.addZero] at z
  rw [value,print,Tape.look,z,ticketRender]

end Arithmetic.Board
#print axioms Arithmetic.Board.bareDef
#print axioms Arithmetic.Board.bareSize
#print axioms Arithmetic.Board.bareOff
#print axioms Arithmetic.Board.bareHere
#print axioms Arithmetic.Board.ticketHere

end IHMS2.Internal.Chart
