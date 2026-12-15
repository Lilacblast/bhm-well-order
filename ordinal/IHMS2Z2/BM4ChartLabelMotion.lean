import IHMS2Z2.BM4ChartExitShapes
import IHMS2Z2.BM4ChartObservationFacts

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


theorem tagSame (d : 0 < w) (p : b.Geom h P) (q : b.Geom h Q)
    (pref : Tape.Prefix (tape P) (tape Q)) :
    (b.shade d h).tag P = (b.shade d h).tag Q ↔
      b.O.agrees (b.stream d 0) (idOf (M:=M) P) (idOf (M:=M) Q) (b.O.lit (min w (h+1))) := by
  unfold Ops.agrees
  rw [b.litAmbient]
  have fit : ∀ i, below i (numeral M (min w (h+1))) →
      ((order hM X).Tie (item (b.value d P) i) (item (b.value d Q) i) ↔
      b.stream d 0 (idOf (M:=M) P) i = b.stream d 0 (idOf (M:=M) Q) i) := by
    intro i l
    have s := b.firstColumn d p (b.fullSlot l)
    have t := b.firstColumn d q (b.fullSlot l)
    rw [value,print,Tape.size] at s t
    have r := b.typed d 0 (b.usable p).2 p.1.2 i s
    have u := b.typed d 0 (b.usable q).2 q.1.2 i t
    rw [value,value,print,print,Tape.look,Tape.look,Scale.Tie,
      Letter.sign pref (Tape.Prefix.self _) q.1.1 r u,
      Letter.sign (Tape.Prefix.self _) pref q.1.1 u r,b.lineItem,b.lineItem]
    exact b.glyphTie _ _
  constructor
  · exact fun e i l => (fit i l).mp (b.shadeTie p e l)
  · intro e
    apply (rootEq _ _ _ (b.valueDef d) _ _).mpr
    intro i l
    have a := (fit i l).mpr (e i l)
    exact ⟨fun _ => ⟨b.firstColumn d q (b.fullSlot l),a.1⟩,fun _ => ⟨b.firstColumn d p (b.fullSlot l),a.2⟩⟩

theorem tagBefore (d : 0 < w) (p : b.Geom h P) (q : b.Geom h Q)
    (pref : Tape.Prefix (tape P) (tape Q))
    (t : b.O.headBefore (min w (h+1)) (b.stream d 0) (idOf (M:=M) Q) (idOf (M:=M) P)) :
    (b.shade d h).lt ((b.shade d h).tag Q) ((b.shade d h).tag P) := by
  obtain ⟨i,l,a,z⟩ := t
  have v : b.O.lt i (b.O.lit w) := by
    rw [b.litAmbient] at l ⊢
    exact b.fullSlot l
  have k : b.strict d 0 (idOf (M:=M) Q) (idOf (M:=M) P) :=
    Or.inr ⟨i,b.room h _ i q.2 v,b.room h _ i p.2 v,a,z⟩
  have u : ¬b.LE d P Q := fun c =>
    (b.printLE d pref (Tape.Prefix.self _) q.1.1
      (b.typed d 0 (b.usable p).2 p.1.2) (b.typed d 0 (b.usable q).2 q.1.2)).mp c k
  refine (b.shadeDrops d h (fun _ => True) P Q trivial trivial u).resolve_left ?_
  intro v
  have m := (b.tagSame d p q pref).mp v i l
  have r := (b.glyphLT _ _).mpr z
  rw [m] at r
  exact r ((localOrder hM X).refl _)

end Arithmetic.Board
#print axioms Arithmetic.Board.tagSame
#print axioms Arithmetic.Board.tagBefore

end IHMS2.Internal.Chart
