import IHMS2Z2.BM4ChartSiteEmbedding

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

open Inner.View (Local)

theorem promoteFamily (l : h+1 < w) (C : Obj hM X → Prop) (dc : Query C)
    (F : Obj hM X) (m : Local ((b.registry d).Level h) F)
    (v : ∀ i j, (b.shade d (h+1)).tag (row F i) = (b.shade d (h+1)).tag (row F j))
    (k : Inner.Well (b.LE d) (Inner.Images ((b.registry d).Family h) F))
    (send : ∀ i A B, Rank B → Before (Tape.bound (tape (row F i))) (left A) →
      Before (left A) B → Stamp.Pays (b.LE d) ((b.registry d).Family h) (row F i) A →
      ∃ R, b.RaisedTo (h+1) A B (row F i) R ∧ C R) :
    ∃ G, Local C G ∧ ∀ i j, b.LE d (row G i) (row G j) → b.LE d (row F i) (row F j) := by
  have r (i) : Rank (Tape.bound (tape (row F i))) := (m i).1.1.1.1
  obtain ⟨A,B,_,u,e,_,p⟩ := Stamp.collective (f := fun x => Tape.bound (tape x))
    (by intro _ _; unfold Tape.bound tape; repeat' pair_rule) r k
  let Z := fun i R => b.RaisedTo (h+1) A B (row F i) R ∧ C R
  have q : Invariant Z := by
    intro _ _ _ _
    unfold Z
    repeat' first | apply b.raisedDef | apply dc | code_rule
  obtain ⟨G,t⟩ := chooseAll (P := Z) q (fun i => send i A B u (p i).1 e (p i).2)
  exact ⟨G,fun i => (t i).2,fun i j =>
    (b.levelEmbedding l (m i) (m j) (v i j) (t i).1 (t j).1 (p i).1 (p j).1).mpr⟩

theorem promoteActual (l : h+1 < w) (F : Obj hM X) (m : Local (b.Actual d h) F)
    (v : ∀ i j, (b.shade d (h+1)).tag (row F i) = (b.shade d (h+1)).tag (row F j))
    (k : Inner.Well (b.LE d) (Inner.Images ((b.registry d).Family h) F)) :
    ∃ G, Local (b.Actual d (h+1)) G ∧
      ∀ i j, b.LE d (row G i) (row G j) → b.LE d (row F i) (row F j) := by
  apply b.promoteFamily l _ (b.actualDef d _) F (fun i => (m i).1) v k
  intro i A B r s u e
  obtain ⟨q,t,g⟩ := b.actualRaise l (m i) s u r e
  exact ⟨_,⟨by rw [idOf_site]; exact t,tape_site ..⟩,g⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.promoteFamily
#print axioms Arithmetic.Board.promoteActual

end IHMS2.Internal.Chart
