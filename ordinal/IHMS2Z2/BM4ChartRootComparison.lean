import IHMS2Z2.BM4ChartActualSites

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

variable (d : 0 < w) {L : Num M → Num M → Prop}

theorem leadingOrder (u : Meets b.O b.input L (b.strict d 0))
    (g : Tape.Good R) (c : Tape.count R = succ (zero M))
    (s : b.Root R i P) (t : b.Root R j Q) :
    b.LE d P Q ↔ ¬ L j i := by
  have lp : b.O.floor (idOf P) = Tape.count R := (u.2.2 _ _ s.1).trans c.symm
  have lq : b.O.floor (idOf Q) = Tape.count R := (u.2.2 _ _ t.1).trans c.symm
  have ap := b.typed d 0 (b.siteStock 1 _ (b.firstGeo s.1)) lp
  have aq := b.typed d 0 (b.siteStock 1 _ (b.firstGeo t.1)) lq
  unfold LE value
  rw [s.2,t.2,b.printLE d (Tape.Prefix.self R) (Tape.Prefix.self R) g ap aq]
  exact not_congr (u.2.1 j i _ _ t.1 s.1)

theorem leading (u : Meets b.O b.input L (b.strict d 0)) (D : Nat → Inner.Layer hM X)
    (bot : (D 0).Bottom)
    (up : ∀ i, i < w-1 → (D i).Up (D (i+1)))
    (down : ∀ i, i < w-1 → (D i).Down (D (i+1)))
    (top : (D (w-1)).Top)
    (inside : ∀ x, b.Actual d 0 x → (D 0).actual x)
    (v : ∀ x y, (D 0).obs.V x y → b.LE d x y) :
    Nonempty (Leading hM X L) := by
  obtain ⟨R,g,c⟩ := Tape.initial hM X
  refine ⟨⟨D,w-1,bot,up,down,top,b.Root R,b.rootDef R,?_,?_,?_⟩⟩
  · intro i k t
    obtain ⟨q,a⟩ := u.1 i k t
    refine ⟨site q R,?_⟩
    rw [Root,idOf_site,tape_site]
    exact ⟨a,rfl⟩
  · exact fun _ _ p => inside _ (b.rootOrigin d g c p (u.2.2 _ _ p.1))
  exact fun _ _ _ _ s t e => (b.leadingOrder d u g c s t).mp (v _ _ e)

end Arithmetic.Board
#print axioms Arithmetic.Board.leadingOrder
#print axioms Arithmetic.Board.leading

end IHMS2.Internal.Chart
