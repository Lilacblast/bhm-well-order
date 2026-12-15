import IHMS2Z2.BM4ChartObservedLevels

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

variable {a : Nat}

private theorem clipRead (f g : Nat → Letter) (s : Schedule) (p n : Nat)
    (e : clip s p (run g p n) = clip base p (run f p n))
    (l : p ≤ i) (r : i < p+n) (u : ∀ j, p ≤ j → j < i → IHMS2.Field.raw (f j)) :
    Echo (s i) (f i) (g i) := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    rw [run,run,clip,clip] at e
    by_cases v : IHMS2.Field.raw (f p)
    · have f₀ : hit (base p) (f p) = false := by
        cases h : f p <;> simp [base,hit,h,IHMS2.Field.raw] at v ⊢
      rw [if_neg (Bool.eq_false_iff.mp f₀)] at e
      cases w : hit (s p) (g p) with
      | true =>
        rw [if_pos w] at e
        have h := (List.cons.inj e).1
        rw [←h] at v
        exact v.elim
      | false =>
        rw [if_neg (by simp [w])] at e
        obtain ⟨z,y⟩ := List.cons.inj e
        rcases Nat.eq_or_lt_of_le l with rfl|l
        · exact .inl ⟨v,w,z.symm⟩
        exact ih _ y l (by omega) (fun j h => u j (by omega))
    have ip : i = p := (Nat.eq_or_lt_of_le l).elim Eq.symm
      (fun t => (v (u _ (Nat.le_refl _) t)).elim)
    subst i
    have f₀ : hit (base p) (f p) = true := by
      cases h : f p <;> simp [hit,h,IHMS2.Field.raw] at v ⊢
    refine .inr ⟨v,?_⟩
    cases w : hit (s p) (g p) with
    | true => rfl
    | false =>
      rw [if_neg (by simp [w]),if_pos f₀] at e
      rw [(List.cons.inj e).1] at w
      cases s p <;> simp [hit] at w

theorem pointText (w h p x : Nat) :
    K.text w h (K.ops.point p x) = (view (K.E w p) (K.T p)).cone h x := by
  rw [text,pointT,Ops.mass,pointR,Ops.span,(K.pointAt p x).2.1]
  rfl

theorem pointMass (p x) : K.ops.mass (K.ops.point p x) = K.ops.span p x := by
  rw [Ops.mass,pointR,Ops.span,(K.pointAt p x).2.1]
  rfl

theorem trackSpan (t : K.Track w h p q a) : K.ops.span q = K.ops.span p :=
  congrArg Layout.len t.layout

theorem trackRead (t : K.Track w h p q a) (m : K.ops.active p h x)
    (l : K.ops.lt i (K.ops.length w (K.ops.point p x)))
    (v : ∀ j, j < i → IHMS2.Field.raw (K.letters w h (K.ops.point p x) j)) :
    Echo (schedule w h a i) (K.letters w h (K.ops.point p x) i)
      (K.letters w h (K.ops.point q x) i) := by
  have b := (K.supportIff w ..).mp m
  have d := relLevel (K.chart t).2.2.2 t.high b
  have r := d.restore b.next
  have z : clip (schedule w h a) 0 (K.text w h (K.ops.point q x)) =
      clip base 0 (K.text w h (K.ops.point p x)) := by
    rw [K.pointText,K.pointText,t.layout]
    unfold Link.cut Link.short at r
    change clip (schedule w h a) 0 (clip base 0 _) = _ at r
    rw [← r]
    apply Eq.symm
    apply clipClip
    intro j c
    cases c <;> cases schedule w h a j <;> simp [base,hit]
  unfold text ribbon at z
  rw [K.pointMass,K.pointMass,K.trackSpan t] at z
  rw [Ops.length,K.pointMass] at l
  apply clipRead _ _ _ 0 (K.ops.span p x * w) z (Nat.zero_le _)
  · rw [Nat.zero_add];exact l
  exact fun j _ => v j

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.pointText
#print axioms Arithmetic.Tables.trackRead

end IHMS2.Internal.Chart
