import IHMS2Z2.BM4ChartPairGraph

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

namespace OP

variable {A W : Code M} {i j k : Num M}

/-- Induction is over the output in the model's definable class of ordinal
    types. No external well-foundedness of a nonstandard chart is assumed. -/
theorem Link.unique (h : Link x y z) (k : Link x y w) : z = w := by
  have d : PredO (fun t : OrdType hM => ∀ a b u, Link a b t → Link a b u → t = u) := by
    intro B x a
    repeat' first | apply link_def | chart_rule
  refine d.ind ?_ z x y w h k
  intro t ih a b u s r
  apply ol.eq
  · intro l
    obtain ⟨i,j,f,g⟩ := r.smaller l
    obtain ⟨c,m,v⟩ := s.earlier f
    exact m.ne (ih c m i j t v g)
  · intro l
    obtain ⟨i,j,f,g⟩ := s.smaller l
    obtain ⟨c,m,v⟩ := r.earlier f
    exact m.ne (ih c (m.trans l) i j u v g)

theorem Link.inc (h : Link x y z) (k : Link a b c) (s : grid x y a b) : ol z c := by
  obtain ⟨u,l,p⟩ := k.earlier s
  exact h.unique p ▸ l

theorem Link.inj (h : Link x y z) (k : Link a b z) : x = a ∧ y = b := by
  rcases grid_tri x y a b with e|l|l
  · exact e
  · exact ((h.inc k l).ne rfl).elim
  · exact ((k.inc h l).ne rfl).elim

theorem Link.reflect (h : Link x y z) (k : Link a b c) (s : ol z c) : grid x y a b := by
  obtain ⟨_,_,l,m⟩ := k.smaller s
  obtain ⟨rfl,rfl⟩ := h.inj m
  exact l

theorem diag (x : OrdType hM) : peak x x = x := by simp [peak,ol.self]

theorem diagonal (h : Link x x y) : ¬ol y x := by
  have d : PredO (fun t : OrdType hM => ∀ z, Link t t z → ¬ol z t) := by
    intro B x a
    repeat' first | apply link_def | chart_rule
  refine d.ind ?_ _ _ h
  intro x ih k u l
  obtain ⟨b,v⟩ := total k k
  exact ih k l b v (v.inc u (.inl (by rw [diag,diag]; exact l)))

theorem represent (z : OrdType hM) : ∃ x y, Link x y z := by
  obtain ⟨u,l⟩ := larger z
  obtain ⟨v,h⟩ := total u u
  obtain ⟨x,y,_,r⟩ := h.smaller (l.right (diagonal h))
  exact ⟨x,y,r⟩

theorem Link.bound (h : Link x y z) : ¬ol z (peak x y) := by
  intro l
  obtain ⟨t,a⟩ := total z z
  exact diagonal a (a.inc h (.inl (by rw [diag]; exact l)))

theorem Link.left (h : Link x y z) : ¬ol z x := fun l => h.bound (l.right (OP.left _ _))

theorem Link.right (h : Link x y z) : ¬ol z y := fun l => h.bound (l.right (OP.right _ _))

noncomputable def pack (x y : OrdType hM) := Classical.choose (total x y)

theorem link (x y : OrdType hM) : Link x y (pack x y) := Classical.choose_spec (total x y)

theorem link_iff : Link x y z ↔ pack x y = z :=
  ⟨fun h => (link x y).unique h,fun e => e ▸ link x y⟩

theorem pack_lt : ol (pack x y) (pack a b) ↔ grid x y a b :=
  ⟨(link x y).reflect (link a b),(link x y).inc (link a b)⟩

theorem pack_eq : pack x y = pack a b ↔ x = a ∧ y = b := by
  constructor
  · exact fun e => (link x y).inj (link_iff.mpr e.symm)
  · rintro ⟨rfl,rfl⟩
    rfl

end OP
#print axioms OP.pack_lt
#print axioms OP.represent

end IHMS2.Internal.Chart
