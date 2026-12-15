import IHMS2Z2.BM4ChartSkolem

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

theorem ol.trans (l : ol x y) (r : ol y z) : ol x z := OrdinalTypes.trans hM l r

theorem ol.ne (l : ol x y) : x ≠ y := fun eq => OrdinalTypes.irrefl hM y (eq ▸ l)

theorem ol.asymm (l : ol x y) : ¬ol y x := fun r => (l.trans r).ne rfl

theorem ol.left (l : ol y z) (r : ¬ol y x) : ol x z :=
  (OrdinalTypes.trichotomy hM x y).elim (fun t => ol.trans t l)
    (fun t => (t.resolve_right r).symm ▸ l)

theorem ol.right (l : ol x y) (r : ¬ol z y) : ol x z :=
  (OrdinalTypes.trichotomy hM y z).elim (fun t => l.trans t) (fun t => t.resolve_right r ▸ l)

theorem ol.self (x : OrdType hM) : ¬ol x x := OrdinalTypes.irrefl hM x

theorem ol.tri (x y : OrdType hM) : ol x y ∨ x = y ∨ ol y x := OrdinalTypes.trichotomy hM x y

theorem ol.eq (l : ¬ol x y) (r : ¬ol y x) : x = y := ((ol.tri x y).resolve_left l).resolve_right r

theorem PredOO.min {p : OrdType hM → OrdType hM → Prop} (d : PredOO p)
    (e : ∃ x y, p x y) :
    ∃ x y, p x y ∧ ∀ u v, p u v → ¬ (ol u x ∨ (u = x ∧ ol v y)) := by
  have f : PredO (fun x => ∃ y, p x y) := by
    intro B x h
    apply D.exO
    exact d (h.drop (Shift.more (Shift.more Shift.start))) O.top
  obtain ⟨x,h,b⟩ := f.min e
  have g : PredO (p x) := fun v => d (O.const x) v
  obtain ⟨y,k,l⟩ := g.min h
  refine ⟨x,y,k,?_⟩
  rintro u v q (t|⟨rfl,t⟩)
  · exact b _ t ⟨_,q⟩
  · exact l _ t q

namespace OP

open Classical in
noncomputable def peak (a b : OrdType hM) := if ol a b then b else a

theorem peak_cases (a b : OrdType hM) : peak a b = a ∨ peak a b = b := by
  unfold peak
  split <;> simp

theorem left (a b : OrdType hM) : ¬ol (peak a b) a := by
  unfold peak
  split
  · exact ol.asymm (by assumption)
  · exact ol.self _

theorem right (a b : OrdType hM) : ¬ol (peak a b) b := by
  unfold peak
  split
  · exact ol.self _
  · assumption

theorem peak_iff : peak a b = x ↔ (ol a b ∧ b = x) ∨ (¬ol a b ∧ a = x) := by
  unfold peak
  split <;> simp_all

def grid (a b c d : OrdType hM) := ol (peak a b) (peak c d) ∨
  peak a b = peak c d ∧ (ol a c ∨ (a = c ∧ ol b d))

theorem grid_irrefl (a b : OrdType hM) : ¬grid a b a b := by simp [grid,ol.self]

theorem grid_trans (l : grid a b c d) (k : grid c d x y) : grid a b x y := by
  rcases l with l|⟨l,u⟩ <;> rcases k with k|⟨k,v⟩
  · exact .inl (l.trans k)
  · exact .inl (k ▸ l)
  · exact .inl (l.symm ▸ k)
  refine .inr ⟨l.trans k,?_⟩
  rcases u with h|⟨rfl,h⟩ <;> rcases v with j|⟨rfl,j⟩
  · exact .inl (h.trans j)
  · exact .inl h
  · exact .inl j
  · exact .inr ⟨rfl,h.trans j⟩

theorem grid_tri (a b c d : OrdType hM) :
    (a = c ∧ b = d) ∨ grid a b c d ∨ grid c d a b := by
  rcases ol.tri (peak a b) (peak c d) with l|e|r
  · exact .inr (.inl (.inl l))
  · rcases ol.tri a c with l|rfl|r
    · exact .inr (.inl (.inr ⟨e,.inl l⟩))
    · rcases ol.tri b d with l|rfl|r
      · exact .inr (.inl (.inr ⟨e,.inr ⟨rfl,l⟩⟩))
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr (.inr (.inr ⟨e.symm,.inr ⟨rfl,r⟩⟩))
    · exact .inr (.inr (.inr ⟨e.symm,.inl r⟩))
  · exact .inr (.inr (.inl r))

theorem peak_def {x y t : Val M B → OrdType hM} (a : O x) (b : O y) (c : O t) :
    D (fun v => peak (x v) (y v) = t v) :=
  (((a.lt b).and (b.eq c)).or ((a.lt b).not.and (a.eq c))).congr fun _ => peak_iff.symm

theorem grid_def {x y z w : Val M B → OrdType hM} (a : O x) (b : O y) (c : O z) (d : O w) :
    D (fun v => grid (x v) (y v) (z v) (w v)) := by
  let p := fun v => ∃ l r, peak (x v) (y v) = l ∧ peak (z v) (w v) = r ∧
    (ol l r ∨ l = r ∧ (ol (x v) (z v) ∨ x v = z v ∧ ol (y v) (w v)))
  have f : D p := by
    unfold p
    repeat' first | apply peak_def | chart_rule
  apply f.congr
  intro v
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact h
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem grid_min {p : OrdType hM → OrdType hM → Prop} (d : PredOO p)
    (e : ∃ x y, p x y) :
    ∃ x y, p x y ∧ ∀ u v, p u v → ¬grid u v x y := by
  have f : PredO (fun z => ∃ x y, p x y ∧ peak x y = z) := by
    intro B x h
    repeat' first | apply d | apply peak_def | chart_rule
  obtain ⟨x,y,h⟩ := e
  obtain ⟨z,b,l⟩ := f.min ⟨_,x,y,h,rfl⟩
  have g : PredOO (fun x y => p x y ∧ peak x y = z) :=
    fun a b => (d a b).and (peak_def a b (O.const _))
  obtain ⟨a,b,⟨h,t⟩,k⟩ := g.min b
  refine ⟨a,b,h,?_⟩
  rintro i j q (m|⟨m,n⟩)
  · exact l _ (t ▸ m) ⟨_,_,q,rfl⟩
  · exact k _ _ ⟨q,m.trans t⟩ n

end OP

end IHMS2.Internal.Chart
