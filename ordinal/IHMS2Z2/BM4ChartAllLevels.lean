import IHMS2Z2.BM4ChartAscendingLevel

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


theorem allLevels (d : 0 < w) : b.ObservedLevels d :=
  ⟨b.deck d,b.bottom d (b.sampleDef d 1) (b.returnDef d 0),
    fun _ t => b.up d (by omega),fun _ t => b.down d (by omega),
    b.topFacts d (by omega),fun _ v => v,fun _ _ u => u⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.allLevels

end IHMS2.Internal.Chart
