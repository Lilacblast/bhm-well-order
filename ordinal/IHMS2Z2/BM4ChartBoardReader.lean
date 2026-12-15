import IHMS2Z2.BM4ChartBoard
import IHMS2Z2.BM4ChartSiteOrder

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

namespace Arithmetic
open Mirror FiniteRules
variable {D : Type}


variable {K : Tables} {w : Nat}

namespace Board
variable (b : Board M K w)

theorem streamExists (d : 0 < w) (h : Nat) :
    ∃ g, BinaryFn (K.stream w h) (M := M) g ∧
      ∀ p i y, b.ops.readAt w h p i y ↔ g p i = y := by
  apply functional2 b.trueNat
  intro B x y z a c l u v r
  exact (b.link.readAt w h u v r).congr (fun _ => K.readAtIff d ..) (fun _ => Iff.rfl)

noncomputable def stream (d : 0 < w) (h : Nat) := (b.streamExists d h).choose
theorem streams (d : 0 < w) (h : Nat) :
    BinaryFn (K.stream w h) (M := M) (b.stream d h) := (b.streamExists d h).choose_spec.1

theorem atPos (d : 0 < w) (h : Nat) (p i y) :
    b.ops.readAt w h p i y ↔ b.stream d h p i = y :=
  (b.streamExists d h).choose_spec.2 ..

def strict (d : 0 < w) (h : Nat) := b.ops.strict w (b.stream d h)

theorem strictLaw (d : 0 < w) (h : Nat) :
    Rel2 (M := M) (fun p q => IHMS2.Field.Lex (K.text w h p) (K.text w h q))
      (b.strict d h) := by
  intro B x y a c u v
  exact (b.link.strict w (b.streams d h) u v).congr (fun _ => K.strictIff ..)
    (fun _ => Iff.rfl)

end Board

end Arithmetic
#print axioms Arithmetic.Board.streams
#print axioms Arithmetic.Board.strictLaw

end IHMS2.Internal.Chart
