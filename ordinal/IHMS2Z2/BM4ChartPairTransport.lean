import IHMS2Z2.BM4ChartPairing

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

open OP

namespace Collapse

variable {P : OrdType hM → Prop} {q : OrdType hM} {C : OrdType hM → OrdType hM → Prop}

theorem peak (h : Collapse P q C) (s : C a x) (t : C b y) :
    C (OP.peak a b) (OP.peak x y) := by
  unfold OP.peak
  by_cases k : ol a b
  · rw [if_pos k,if_pos ((h.lt s t).mp k)]
    exact t
  · rw [if_neg k,if_neg (mt (h.lt s t).mpr k)]
    exact s

theorem grid (h : Collapse P q C) (s : C a x) (t : C b y) (u : C c z) (v : C d w) :
    OP.grid a b c d ↔ OP.grid x y z w := by
  unfold OP.grid
  rw [h.lt (h.peak s t) (h.peak u v),h.eq (h.peak s t) (h.peak u v),h.lt s u,h.eq s u,h.lt t v]

def Paired (P : OrdType hM → Prop) := ∀ {a b}, P (pack a b) ↔ P a ∧ P b

private theorem reach (r : OP.grid a b x y) (s : ol x q) (t : ol y q) :
    ol a q ∧ ol b q := by
  have g : ol (OP.peak x y) q := by
    rcases peak_cases x y with e|e
    · rw [e];exact s
    · rw [e];exact t
  have f : ol (OP.peak a b) q := r.elim (fun l => l.trans g) (fun l => l.1.symm ▸ g)
  exact ⟨f.left (left a b),f.left (right a b)⟩

/-- Pairing survives the collapse of any hull closed under pairing and
    both projections. Predecessors of a pair have both coordinates in
    the grid already covered by the target segment. -/
theorem pairLink (h : Collapse P q C) (p : Paired P)
    (s : C a x) (t : C b y) (r : C c z) (u : Link a b c) : Link x y z := by
  have d : PredO (fun c : OrdType hM => ∀ a b x y z, C a x → C b y → C c z →
      Link a b c → Link x y z) := by
    intro B c g
    have j : PredOO C := h.represented
    repeat' first | apply j | apply link_def | chart_rule
  refine d.ind ?_ c a b x y z s t r u
  intro c ih a b x y z ax by' cz ab
  obtain ⟨w,f⟩ := total x y
  apply link_iff.mpr
  rw [link_iff.mp f]
  apply ol.eq
  · intro l
    obtain ⟨v,vw⟩ := h.back (l.trans (h.tgt cz))
    obtain ⟨i,j,m⟩ := represent v
    have k := p.mp (link_iff.mp m ▸ h.src vw)
    obtain ⟨i',ii⟩ := h.forward k.1
    obtain ⟨j',jj⟩ := h.forward k.2
    have r := (h.lt vw cz).mpr l
    have g := (h.grid ii jj ax by').mp (m.reflect ab r)
    exact (ih v r i j i' j' w ii jj vw m |>.inc f g).ne rfl
  · intro l
    obtain ⟨i,j,m,g⟩ := f.smaller l
    obtain ⟨ri,rj⟩ := reach m (h.tgt ax) (h.tgt by')
    obtain ⟨i',ii⟩ := h.back ri
    obtain ⟨j',jj⟩ := h.back rj
    obtain ⟨w',ww⟩ := h.forward (p.mpr ⟨h.src ii,h.src jj⟩)
    have k := link i' j'
    have e := k.inc ab ((h.grid ii jj ax by').mpr m)
    exact ((h.lt ww cz).mp e).ne ((ih _ e i' j' i j _ ii jj ww k).unique g)

theorem pairing (h : Collapse P q C) (p : Paired P)
    (s : C a x) (t : C b y) : C (pack a b) (pack x y) := by
  obtain ⟨z,w⟩ := h.forward (p.mpr ⟨h.src s,h.src t⟩)
  exact (link_iff.mp (h.pairLink p s t w (link a b))).symm ▸ w

end Collapse

#print axioms Collapse.pairing

end IHMS2.Internal.Chart
