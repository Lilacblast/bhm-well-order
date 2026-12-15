import IHMS2Z2.BM4ChartSiblingSigns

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

open Grid
variable {c e : Num M}

def Stamped (d : 0 < w) (A B P Y : Obj hM X) :=
  ∃ c, b.PanelAt P c ∧ len Y = b.O.one c ∧
    ∀ i, below i (b.O.one c) →
      b.RaisedTo 0 A B (b.pieceAt P c i) (item Y i) ∧
      (b.registry d).Draw 0 (b.pieceAt P c i) (item Y i)

theorem stampedDef (d : 0 < w) (A B : Obj hM X) : Binary (b.Stamped d A B) := by
  intro _ _ _ _
  unfold Stamped
  repeat' first | apply b.panelDef | apply lenDef | apply b.raisedDef |
    apply (b.registry d).draw | apply b.pieceAtDef | apply itemDef | board_rule b

theorem getStamped (d : 0 < w) (g : b.Geom 1 P)
    (a : Before (Tape.bound (tape P)) (left A)) (z : Before (left A) B)
    (r : Rank B) : ∃ Y, b.Stamped d A B P Y := by
  obtain ⟨c,t⟩ := b.hasPanel g
  let D := fun i y => below i (b.O.one c) →
    b.RaisedTo 0 A B (b.pieceAt P c i) y ∧ (b.registry d).Draw 0 (b.pieceAt P c i) y
  have u : Invariant D := by
    intro _ _ _ _
    unfold D
    repeat' first | apply b.raisedDef | apply (b.registry d).draw | apply b.pieceAtDef | code_rule
  have m (i) : ∃ y, D i y := by
    by_cases p : below i (b.O.one c)
    · have s := b.pieceBegin d g t p
      have h : Before (Tape.bound (tape (b.pieceAt P c i))) (left A) := by
        rw [pieceAt,tape_focus];exact a
      obtain ⟨q,f,v,j⟩ := b.firstLift s h z r d
      exact ⟨_,fun _ => ⟨⟨by rw [idOf_site];exact f,tape_site ..⟩,v,j⟩⟩
    exact ⟨P,fun q => (p q).elim⟩
  obtain ⟨R,s⟩ := chooseAll (P := D) u m
  refine ⟨couple (token hM X (b.O.one c)) R,c,t,?_,?_⟩
  · rw [len,left_couple,read_token]
  intro i l
  rw [item,right_couple]
  exact s i l

theorem stampedSorted (g : b.Geom 1 P) (a : Before (Tape.bound (tape P)) (left A))
    (u : b.Stamped d A B P Y) : Sorted (b.LE d) Y := by
  obtain ⟨c,t,e,f⟩ := u
  intro i j l r
  rw [e] at r
  have h := below_trans hM l r
  exact (b.pieceLift d g g t t r h (f _ r).1 (f _ h).1 a a).mp (b.pieceSorted d g t l r)

theorem stampedChild (u : b.Stamped d A B P Y) (v : In Y Z) : b.Child d 0 P Z := by
  obtain ⟨c,t,e,f⟩ := u
  obtain ⟨i,l,rfl⟩ := v
  rw [e] at l
  exact ⟨_,(t.2.2 i l).1,(f _ l).2⟩

theorem stampedSign (g : b.Geom 1 P) (k : b.Geom 1 Q)
    (a : Before (Tape.bound (tape P)) (left A)) (o : Before (Tape.bound (tape Q)) (left A))
    (u : b.Stamped d A B P Y) (v : b.Stamped d A B Q Z)
    (t : (b.colors d).tag P = (b.colors d).tag Q)
    (l : Weak (b.LE d) Y Z) : b.LE d P Q := by
  obtain ⟨c,s,e,f⟩ := u
  obtain ⟨c',s',e',f'⟩ := v
  unfold Weak at l
  rw [e,e'] at l
  apply b.parentSign g k s s' t
  intro i h
  obtain ⟨p,r⟩ := l i h
  exact ⟨p,(b.pieceLift d g k s s' h p (f i h).1 (f' i p).1 a o).mpr r⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.stampedDef
#print axioms Arithmetic.Board.getStamped
#print axioms Arithmetic.Board.stampedSorted
#print axioms Arithmetic.Board.stampedChild
#print axioms Arithmetic.Board.stampedSign

end IHMS2.Internal.Chart
