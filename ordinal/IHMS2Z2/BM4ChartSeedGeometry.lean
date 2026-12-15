import IHMS2Z2.BM4ChartCertifiedProjections
import IHMS2Z2.BM4ChartMatrixSeeds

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

open IHMS2.Copies IHMS2.Marked IHMS2.Field IHMS2.Field.Letter
open IHMS2.Spine IHMS2.Link

namespace Tables
variable (K : Tables)
variable {p q i j k h l w x y z n r : Nat}

variable {A : Rows} {f g : Nat → Nat}

theorem lengthUnique (a : Lengths A n f) (b : Lengths A n g) (l : x < n) :
    f x = g x := by
  have h := a.bound _ l
  have k := b.bound _ l
  rcases Nat.lt_trichotomy (f x) (g x) with d|d|d
  · exact False.elim (Nat.not_lt_of_ge (a.outside x l (by omega))
      (b.inside x l (x+f x) (by omega) (by omega)))
  · exact d
  exact False.elim (Nat.not_lt_of_ge (b.outside x l (by omega))
    (a.inside x l (x+g x) (by omega) (by omega)))

theorem refreshSizes (d : BSource A n f) (u : Lengths A n g) : BSource A n g := by
  refine ⟨u,d.base,d.canon,?_⟩
  intro k pos x v y xv vy yn a gap b high
  have hv := lengthUnique d.sizes u (Nat.lt_trans vy yn)
  have hx := lengthUnique d.sizes u (Nat.lt_trans xv (Nat.lt_trans vy yn))
  have hy := lengthUnique d.sizes u yn
  simp only [ConeLT,← hv,← hy]
  apply d.range k pos x v y xv vy yn a gap b
  intro z seg zy eq
  simpa only [ConeLT,hx,lengthUnique d.sizes u (Nat.lt_trans zy yn)] using high z seg zy eq

theorem sizeIff (c : K.T p = Marked.encode A) :
    K.ops.lengths p ↔ Lengths A (K.ops.width p) (K.ops.span p) := by
  have k (x y) : K.ops.rises p 0 x y ↔ A 0 x < A 0 y := by
    change K.ops.smaller (K.ops.cell p 0 x) (K.ops.cell p 0 y) ↔ _
    rw [K.smallerIff]
    change key (K.T p 0 x) < key (K.T p 0 y) ↔ _
    rw [c]
    exact Nat.succ_lt_succ_iff
  unfold Ops.lengths
  simp only [k]
  change (∀ x, x < K.ops.width p →
    0 < K.ops.span p x ∧ ¬ K.ops.width p < x + K.ops.span p x ∧
    (∀ y, x < y → y < x + K.ops.span p x → A 0 x < A 0 y) ∧
    (x + K.ops.span p x < K.ops.width p → ¬ A 0 x < A 0 (x + K.ops.span p x))) ↔ _
  simp only [Nat.not_lt]
  exact ⟨fun u => ⟨fun i l => ⟨(u i l).1,(u i l).2.1⟩,
    fun i l => (u i l).2.2.1,fun i l => (u i l).2.2.2⟩,
    fun u i l => ⟨(u.bound i l).1,(u.bound i l).2,u.inside i l,u.outside i l⟩⟩

variable {s : Nat → Nat} {d : Nat → Nat → Nat}

theorem seedIff (b : ∀ j x, d i (K.join j x) = A j x) :
    K.ops.startSheet s d i p ↔
      0 < K.ops.width p ∧ K.ops.root p = 0 ∧ K.ops.floor p = 0 ∧ K.ops.width p = s i ∧
        Lengths A (K.ops.width p) (K.ops.span p) ∧ K.T p = Marked.encode A := by
  constructor
  · rintro ⟨l,r,g,w,f,t⟩
    have c : K.T p = Marked.encode A := by
      funext j x
      rw [T,t]
      change K.letter (K.join 0 (d i (K.join j x))) = num (A j x)
      rw [b,K.atNumber]
    exact ⟨l,r,g,w,(K.sizeIff c).mp f,c⟩
  rintro ⟨l,r,g,w,f,c⟩
  refine ⟨l,r,g,w,(K.sizeIff c).mpr f,?_⟩
  intro j x
  apply (K.same ..).mp
  change K.T p j x = K.letter (K.join 0 (d i (K.join j x)))
  rw [c,b,K.atNumber];rfl

theorem seedOriginal {f} (b : ∀ j x, d i (K.join j x) = A j x)
    (pos : 0 < w) (v : BSource A (s i) f) (pad : Marked.blank (Marked.encode A) w)
    (e : K.ops.startSheet s d i p) : K.Original w p := by
  obtain ⟨l,r,_,m,len,c⟩ := (K.seedIff b).mp e
  rw [←m] at v
  exact ⟨pos,r.symm ▸ l,A,refreshSizes v len,pad,c⟩

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.seedIff
#print axioms Arithmetic.Tables.seedOriginal

end IHMS2.Internal.Chart
