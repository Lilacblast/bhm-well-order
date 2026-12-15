import IHMS2Z2.BM4ChartPeakExits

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


theorem peakHigh (l : h+1 < w) (m : Local (b.Available d h) F)
    (paid dest : Obj hM X → Prop) (dc : Query dest)
    (low : ∀ i y Q, b.NewAt (h+1) (row F i) y →
      (b.registry d).Draw h (b.focus (row F i) y) Q → paid Q)
    (send : ∀ P A B, b.Peak d h F P → Rank B → Before (Tape.bound (tape P)) (left A) →
      Before (left A) B → Stamp.Pays (b.LE d) ((b.registry d).Family h) P A →
      ∃ R, b.RaisedTo (h+1) A B P R ∧ dest R) :
    (b.observe d h).High (b.shade d (h+1)) (b.Peak d h F) paid
      ((b.registry d).Family h) (b.LE d) dest where
  defn := b.peakDef d h F
  drops := b.shadeDrops d (h+1) _
  facts := b.coloredFacts (Nat.le_of_lt l) _ (b.peakDef d h F) (fun _ => b.peakLevel)
    (fun _ p => b.baseOfReady (b.peakAvailable (Nat.le_of_lt l) m p).1)
    (b.peakClosed (Nat.le_of_lt l)) (fun _ p => (b.peakRange m p).1)
  exits := by
    intro k P Q p e
    rcases b.peakExits (Nat.le_of_lt l) m p.1 e with z|⟨v,u⟩|⟨i,y,t,q⟩
    · exact Or.inl z
    · exact Or.inr (Or.inl ⟨v,p.2 ▸ u⟩)
    exact Or.inr (Or.inr (low i y _ t q))
  promote := by
    intro k G v a
    exact b.promoteFamily l dest dc G (fun i => b.peakLevel (v i).1)
      (fun i j => (v i).2.trans (v j).2.symm) a (fun i A B => send _ A B (v i).1)

end Arithmetic.Board
#print axioms Arithmetic.Board.peakHigh

end IHMS2.Internal.Chart
