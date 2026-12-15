import IHMS2Z2.BM4ChartBoardReader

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


def firstSite {D} (O : Ops D) (I : D → D → Prop) (i q : D) :=
  ∃ p, I i p ∧ O.lift 0 p q

def Meets {D} (O : Ops D) (I : D → D → Prop) (R S : D → D → Prop) :=
  (∀ i j, R j i → ∃ q, firstSite O I i q) ∧
  (∀ i j p q, firstSite O I i p → firstSite O I j q → (S p q ↔ R i j)) ∧
  (∀ i q, firstSite O I i q → O.floor q = O.lit 1)


variable {K : Tables} {w : Nat}

namespace Board
variable (b : Board M K w)

def First := firstSite b.ops b.input

theorem firstLaw : Rel2 (firstSite K.ops b.initial) b.First := by
  intro B x y a c u v
  exact Law.ex (f := fun t p => b.initial (x t) p ∧ K.ops.lift 0 p (y t))
    (g := fun t p => b.input (a t) p ∧ b.ops.lift 0 p (c t))
    ((b.mirror u.up Twin.top).and (b.link.lift 0 Twin.top v.up))

theorem matchFirst (d : 0 < w) {R : Nat → Nat → Prop} {L : Num M → Num M → Prop}
    (f : Rel2 R L)
    (a : Meets K.ops b.initial R (fun p q => IHMS2.Field.Lex (K.text w 0 p) (K.text w 0 q))) :
    Meets b.ops b.input L (b.strict d 0) := by
  refine transfer b.trueNat ?_ a
  have e := b.link
  unfold Meets
  apply Law.and
  · apply Law.all
    apply Law.all
    apply Law.imp (f Twin.top Twin.top.up)
    apply Law.ex
    exact b.firstLaw Twin.top.up.up Twin.top
  apply Law.and
  · apply Law.all
    apply Law.all
    apply Law.all
    apply Law.all
    exact (b.firstLaw Twin.top.up.up.up Twin.top.up).imp
      ((b.firstLaw Twin.top.up.up Twin.top).imp
        ((b.strictLaw d 0 Twin.top.up Twin.top).iff (f Twin.top.up.up.up Twin.top.up.up)))
  apply Law.all
  apply Law.all
  apply Law.imp (b.firstLaw Twin.top.up Twin.top)
  exact (e.one.app (e.two.app (e.one.app Value.top))).eq (e.lit 1)

theorem firstGeo {i q : Num M} (a : b.First i q) :
    b.ok (b.ops.geo 1 q) := by
  obtain ⟨p,t,u⟩ := a
  have s : b.ok (b.ops.source p) := b.closed _
    ⟨0,Nat.zero_le _,.inl (.inl ⟨p,⟨i,t⟩,rfl⟩)⟩
  have c : b.ok (b.ops.beginAt p) := b.closed _
    ⟨0,Nat.zero_le _,.inl (.inr (.inr (.inl ⟨p,s,rfl⟩)))⟩
  exact b.closed _ ⟨0,Nat.zero_le _,.inr (.inr (.inr (.inl (.inl ⟨p,q,c,u,.inl rfl⟩))))⟩

end Board

end Arithmetic
#print axioms Arithmetic.Board.matchFirst
#print axioms Arithmetic.Board.firstGeo

end IHMS2.Internal.Chart
