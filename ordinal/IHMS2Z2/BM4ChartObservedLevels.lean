import IHMS2Z2.BM4ChartFinalRow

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

variable {points step : Obj hM X → Obj hM X → Prop}

theorem finalRow (a : Binary points) (l : h+1 = w)
    (f : ∀ k, (b.observations d a (b.returnDef d h)).Facts ((b.shade d (h+1)).Slice (b.Actual d h) k)) :
    (b.layer d h a (b.returnDef d h)).FinalRow :=
  ⟨f,fun v => b.lastStep l v.1⟩

/-- Observation hypotheses are stated only at the actual physical rows. -/
def ObservedLevels (d : 0 < w) :=
  ∃ D : Nat → Inner.Layer hM X,
    (D 0).Bottom ∧
    (∀ i, i < w-1 → (D i).Up (D (i+1))) ∧
    (∀ i, i < w-1 → (D i).Down (D (i+1))) ∧
    (D (w-1)).FinalRow ∧
    (∀ x, b.Actual d 0 x → (D 0).actual x) ∧
    ∀ x y, (D 0).obs.V x y → b.LE d x y

theorem leadingObserved (d : 0 < w) {L : Num M → Num M → Prop}
    (u : Meets b.O b.input L (b.strict d 0)) (a : b.ObservedLevels d) :
    Nonempty (Leading hM X L) := by
  obtain ⟨D,bot,up,down,top,inside,v⟩ := a
  let m := w-1
  let J := fun i => if i ≤ m then D i else (D m).ceiling
  have lo (i) (l : i ≤ m) : J i = D i := if_pos l
  have hi : J (m+1) = (D m).ceiling := if_neg (Nat.not_succ_le_self _)
  obtain ⟨R,g,c⟩ := Tape.initial hM X
  refine ⟨⟨J,m+1,?_,?_,?_,?_,b.Root R,b.rootDef R,?_,?_,?_⟩⟩
  · rw [lo _ (Nat.zero_le _)];exact bot
  · intro i l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with h|rfl
    · rw [lo _ (Nat.le_of_lt h),lo _ h];exact up i h
    rw [lo _ (Nat.le_refl _),hi];exact Inner.Layer.ceilingUp _
  · intro i l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with h|rfl
    · rw [lo _ (Nat.le_of_lt h),lo _ h];exact down i h
    rw [lo _ (Nat.le_refl _),hi];exact Inner.Layer.ceilingDown _ top
  · rw [hi];exact Inner.Layer.ceilingTop _
  · intro i k t
    obtain ⟨q,a⟩ := u.1 i k t
    refine ⟨site q R,?_⟩
    rw [Root,idOf_site,tape_site]
    exact ⟨a,rfl⟩
  · rw [lo _ (Nat.zero_le _)]
    exact fun _ _ p => inside _ (b.rootOrigin d g c p (u.2.2 _ _ p.1))
  rw [lo _ (Nat.zero_le _)]
  exact fun _ _ _ _ s t e => (b.leadingOrder d u g c s t).mp (v _ _ e)

end Arithmetic.Board
#print axioms Arithmetic.Board.finalRow
#print axioms Arithmetic.Board.leadingObserved

end IHMS2.Internal.Chart
