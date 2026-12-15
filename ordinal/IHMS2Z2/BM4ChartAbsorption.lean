import IHMS2Z2.BM4ChartSmall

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

variable {a b c d e f x y z u v w : OrdType hM}

open OP Machine
variable {X : Real M}

namespace Inner

variable {i j k : OrdType hM → OrdType hM} {f g : OrdType hM → Num M}
variable {p r : OrdType hM → Prop}

variable {U V W : OrdType hM → SetOf hM X}

variable {R S T : SetOf hM X}

variable {L : Num M → SetOf hM X → SetOf hM X → Prop}
variable {i' j' n m : Num M}
open DiagramColumns (below_succ below_zero)

namespace View
variable (O : View hM X)
variable {A : Obj hM X → Prop}
variable {B C F Y Z s' p' x' y' z' t' d' : Obj hM X}

variable {O}

namespace Facts
variable (h : O.Facts A)


include h in
theorem liftAlong (path : Path (O.link A) (fun z => O.le t' (O.value z)) x' y')
    (tx : O.le t' (O.value x')) : O.Seen y' t' d' → O.Seen x' t' d' := by
  have d : Query (fun z => O.Seen z t' d' → O.Seen x' t' d') := by
    intro _ _
    repeat' first | apply O.seenDef | code_rule
  exact path.fold d (fun _ e a => h.links e.1 e.2 _ _ tx (.inr a))
    (fun _ _ w k e a => w (h.links e.1 e.2 _ _ k (.inr a)))

theorem absorption : h.problem.Absorption := by
  intro v x z e path vx a
  obtain ⟨b,l⟩ := vx a
  have g := (e a).2
  refine ⟨b,l,?_⟩
  intro p m
  have r := O.tr (h.cap a m) l
  have s := O.tr (h.cap a m) g.1
  obtain ⟨q,w,t,u⟩ := g.2 p m
  apply h.liftAlong (x' := x) (y' := z) (t' := left p) (d' := right p) _ r ⟨q,w,t,u⟩
  exact Path.map path (fun _ k => k.elim (fun j => O.tr r (j b).2)
    (fun j => O.tr s (j (e a).1).2))

theorem downCase (a : A s') (b : A x') (l : ¬O.V s' x') (d : ¬O.V x' y')
    (v : h.problem.Via x' y' z') : ¬h.problem.E s' z' := by
  intro e
  have r := O.vt ((O.cmp _ _).resolve_left l) (e a).2.1
  rcases v.2 with t|⟨u,_⟩
  · subst z';exact d r
  exact d (u.elim (fun k => (k b).2) (fun k => O.vt r (k (e a).1).2))

theorem upCase (a : A s') (b : A x') (t : O.step s' p')
    (l : ¬O.V s' x') (f : ¬O.V p' y') (u : O.V s' p') (w : O.V x' y')
    (v : h.problem.Via x' y' z') : ¬h.problem.E s' z' := by
  intro e
  have xs := (O.cmp _ _).resolve_left l
  have xz := O.vt xs (e a).2.1
  obtain ⟨q,m,lq,rq⟩ := h.links a t (O.value x') (O.value p') xs
    (.inl ⟨O.vt xs u,O.refl _⟩)
  obtain ⟨c,n,lc,rc⟩ := (e a).2.2 _ m
  have seen : O.Seen z' (O.value x') (O.value y') :=
    ⟨c,n,O.tr lq lc,O.tr ((O.cmp _ _).resolve_left f) (O.tr rq rc)⟩
  apply h.range b v.1.2 (h.ne b v.1.2 w)
  rcases v.2 with j|⟨_,p⟩
  · subst z';exact seen
  exact h.liftAlong (p.map (fun _ g => g.elim (fun k => (k b).2)
    (fun k => O.vt xz (k (e a).1).2))) w seen

end Facts
end View
end Inner
#print axioms Inner.View.Facts.absorption
#print axioms Inner.View.Facts.upCase

end IHMS2.Internal.Chart
