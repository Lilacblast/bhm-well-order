import IHMS2Z2.BM4ChartGridAction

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
variable {r : Nat}


open scoped Classical

theorem rowRole (d : 0 < w) (u : h < w) (v : r < w) (p i)
    (t : pos w r i ≠ pos w h (zero M)) :
    role w h (b.line d 0 p) (pos w r i) =
      if r = h ∧ b.O.gate p h (b.O.root p) (plus (b.O.root p) i)
      then Role.active else Role.idle := by
  have a : (∃ k, pos w r i = pos w h k ∧ Gate w (b.line d 0 p) h (zero M) k) ↔
      r = h ∧ b.O.gate p h (b.O.root p) (plus (b.O.root p) i) := by
    have e := b.gridGate d u p (zero M) i
    rw [b.addZero] at e
    constructor
    · rintro ⟨k,m,z⟩
      have f := Boundary.posRow hM b.ambientArithmetic v u m
      subst r
      have j := aligned hM b.ambientArithmetic u _ _ m
      subst k
      exact ⟨rfl,e.mp z⟩
    rintro ⟨rfl,z⟩
    exact ⟨i,rfl,e.mpr z⟩
  unfold role
  simp only [if_neg t,a]

theorem promoted (d : 0 < w) (u : h < w) (a : b.O.lift h p q) (s : b.O.stock p)
    (g : Tape.Good P) (e : b.O.floor p = Tape.count P) :
    Promoted w h P (b.line d 0 p) (b.line d 0 q) (b.O.load p (b.O.lit h) (b.O.root p)) := by
  refine ⟨g,(b.rawLine d s e).fits,?_,?_⟩
  · rw [lineLen,lineLen]
    unfold Ops.length Ops.mass Ops.span
    rw [a.1.1,a.1.2.1]
  intro n _
  rw [←e]
  by_cases k : n = pos w h (zero M)
  · subst n
    rw [role,if_pos rfl,Act]
    exact b.baseAction d u a
  obtain ⟨j,v,i,rfl⟩ := b.splitPos d n
  rw [b.rowRole d u v _ _ k]
  by_cases m : j = h
  · subst j
    have t : plus (b.O.root p) i ≠ b.O.root p := by
      intro l
      have r := DiagramPairing.add_left_injective hM (l.trans (b.addZero _).symm)
      exact k (congrArg (pos w h) r)
    have f := a.2.2.2.2 _ t
    by_cases r : b.O.gate p h (b.O.root p) (plus (b.O.root p) i)
    · rw [if_pos ⟨rfl,r⟩,Act]
      apply b.shiftedCell d u s
      rw [←a.1.2.1]
      exact f.1 r
    rw [if_neg (fun e => r e.2),Act]
    apply b.equalDigit d u
    rw [←a.1.2.1]
    exact (f.2 r).symm
  rw [if_neg (fun e => m e.1),Act]
  apply b.equalDigit d v
  rw [←a.1.2.1]
  apply a.1.2.2
  rcases Nat.lt_or_gt_of_ne m with e|e
  · exact b.lit_ne e
  exact (b.lit_ne e).symm

end Arithmetic.Board
#print axioms Arithmetic.Board.rowRole
#print axioms Arithmetic.Board.promoted

end IHMS2.Internal.Chart
