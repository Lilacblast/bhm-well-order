import IHMS2Z2.BM4ChartReturnLabels
import IHMS2Z2.BM4ChartObservedLevels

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


theorem coloredFacts (l : h+1 ≤ w) (C : Obj hM X → Prop) (c : Query C)
    (g : ∀ P, C P → (b.registry d).Level h P)
    (a : ∀ P, C P → b.BaseNum (h+1) P)
    (cl : ∀ {P Q}, C P → b.ReturnStep d h P Q → C Q)
    (r : ∀ P, C P → b.RangeOK d (h+1) (idOf P)) (k) :
    (b.observe d h).Facts ((b.shade d (h+1)).Slice C k) := by
  apply b.facts l _ _ (fun P v => g P v.1) _ (fun P v => r P v.1)
  · intro _ _
    apply (b.shade d (h+1)).sliceDef c <;> code_solve
  · intro P Q v e
    exact ⟨cl v.1 e,(b.returnTag (a P v.1) e).symm.trans v.2⟩

theorem actualFacts (d : 0 < w) (l : h+1 ≤ w) (k) :
    (b.observe d h).Facts ((b.shade d (h+1)).Slice (b.Actual d h) k) :=
  b.coloredFacts l _ (b.actualDef d h) (fun _ v => v.1) (fun _ => b.actualBase)
    (fun v e => b.returnActual l v e) (fun _ => b.actualRange) k

theorem topFacts (d : 0 < w) (l : h+1 = w) : (b.deck d h).FinalRow :=
  b.finalRow (b.sampleDef d (h+1)) l (b.actualFacts d (Nat.le_of_eq l))

end Arithmetic.Board
#print axioms Arithmetic.Board.coloredFacts
#print axioms Arithmetic.Board.actualFacts
#print axioms Arithmetic.Board.topFacts

end IHMS2.Internal.Chart
