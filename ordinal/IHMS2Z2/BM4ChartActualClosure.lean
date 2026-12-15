import IHMS2Z2.BM4ChartSupportTransfer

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

theorem onProjects (v : b.Projects h P Q) (x) : b.OnSite h P x ↔ b.OnSite h Q x := by
  obtain ⟨_,_,r⟩ := v
  exact b.sameSupport _ _ _ _ x r

theorem cellProjects (l : h ≤ u) (v : b.Projects h P Q) (m : b.OnSite h P x) :
    b.O.cell (idOf P) (b.O.lit u) x = b.O.cell (idOf Q) (b.O.lit u) x := by
  obtain ⟨_,_,r⟩ := v
  exact b.fixedCell _ _ l _ _ _ _ r m

theorem actualPlain (v : b.Actual d h P) (m : b.OnSite (h+1) P x) :
    b.O.plain (idOf P) (b.O.lit (h+1)) x := by
  obtain ⟨_,Y,u,r⟩ := v
  unfold Ops.plain Ops.flag
  rw [← b.cellProjects (Nat.le_refl _) r ((b.onProjects r _).mpr m)]
  exact b.originalPlain _ u.2 _ _

theorem actualClosed (l : h+1 ≤ w) (v : b.Actual d h P) (m : b.OnSite (h+1) P x)
    (g : (b.registry d).Draw h (b.focus P x) Q) :
    b.Actual d h Q := by
  obtain ⟨_,Y,u,r⟩ := v
  have t := (b.onProjects r _).mpr m
  exact ⟨g.1,b.focus Y x,b.atOrigin u t.2.2,b.across l r t g.2⟩

theorem actualAvailable (l : h+1 < w) (v : b.Actual d h P) :
    b.Available d h P := by
  obtain ⟨g,Y,u,r⟩ := v
  exact b.availablePass (b.availableOrigin u l d) (Nat.le_of_lt l) g.1 r

theorem actualRaise (l : h+1 < w) (v : b.Actual d h P)
    (a : Before (Tape.bound (tape P)) (left A)) (z : Before (left A) B) (r : Rank B)
    (p : Stamp.Pays (b.LE d) ((b.registry d).Family h) P A) :
    ∃ q, b.O.lift (h+1) (idOf P) q ∧
      b.Actual d (h+1) (site q (Tape.push (tape P) A B)) := by
  obtain ⟨q,k,g,u⟩ := b.paidRaise (Nat.le_of_lt l) (b.actualAvailable l v) v.1 a z r p
  obtain ⟨_,Y,t,e⟩ := v
  exact ⟨q,k,g,Y,t,b.upward (Nat.le_of_lt l) (b.originReady t (Nat.zero_lt_succ _) l) e u⟩

theorem sendLevel (l : h+1 ≤ w) (v : (b.registry d).Level (h+1) P)
    (m : b.OnSite (h+2) P x) (g : (b.registry d).Draw h (b.focus P x) Q)
    (a : Before (Tape.bound (tape Q)) (left A)) (z : Before (left A) B) (r : Rank B)
    (p : Stamp.Pays (b.LE d) ((b.registry d).Family h) Q A) :
    ∃ q, b.O.lift (h+1) (idOf Q) q ∧
      let R := site q (Tape.push (tape Q) A B)
      (b.registry d).Level (h+1) R ∧ b.Projects (h+2) (b.focus P x) R := by
  have u := b.availableAt (b.availableLevel v l).2 l m
  have e := b.availablePass u l g.1.1 g.2
  obtain ⟨q,k,t,f⟩ := b.paidRaise l e g.1 a z r p
  exact ⟨q,k,t,b.upward l u.1 g.2 f⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.actualPlain
#print axioms Arithmetic.Board.actualClosed
#print axioms Arithmetic.Board.actualAvailable
#print axioms Arithmetic.Board.actualRaise
#print axioms Arithmetic.Board.sendLevel

end IHMS2.Internal.Chart
