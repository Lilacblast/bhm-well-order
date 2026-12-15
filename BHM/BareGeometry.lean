import BHM.AfterAddress

namespace IHMS2.Marked
open Copies Spine Field Letter Link

variable {E : Layout} {T U : Sheet} {x y z r s h i j v k w t n m a b p : Nat}

noncomputable def uncover (T : Sheet) (h r) := unveil T (spot r h)

theorem lexIrrefl (l) : ¬ Lex l l := by
  induction l with
  | nil => intro t;exact t
  | cons x l ih => exact fun t => t.elim (fun e => apart x x e rfl) (fun k => ih k.2)

theorem uncoverLow (l : i < h) : uncover T h r i x = T i x :=
  unveilLow (fun _ _ e => Nat.le_of_eq e.2) l

theorem uncoverKey (l : i < h) : keys (uncover T h r) i = keys T i := by
  funext x;unfold keys;rw [uncoverLow l]

theorem uncoverPath (l : i ≤ h) : path (keys (uncover T h r)) i = path (keys T) i := by
  funext x;exact unveilPath (fun _ _ e => Nat.le_of_eq e.2) l x

theorem uncoverSup (l : i ≤ h) : support E (uncover T h r) i = support E T i :=
  fixedSupport (fun _ _ e => Nat.le_trans l (Nat.le_of_eq e.2))

theorem uncoverLaw (l : i < h) (f : Law E T i (support E T (i+1) r)) :
    Law E (uncover T h r) i (support E (uncover T h r) (i+1) r) := by
  have p := Nat.le_of_lt l
  have c : Carry E T (uncover T h r) i (support E T (i+1) r) := by
    refine ⟨closedSupport ..,?_,⟨0,?_⟩,?_,?_⟩
    · intro x y _ _ z;rw [segment,segment,uncoverPath p]
    · intro x _;rw [uncoverKey l,Nat.add_zero]
    · intro x y u v t
      rcases Nat.eq_or_lt_of_le (pathLimit t.1) with e|e
      · subst y
        have tr (M : Sheet) : TailSame M i x x ∧ TailFalls M i x x :=
          ⟨fun _ _ => rfl,fun _ _ _ u => apart _ _ u rfl⟩
        exact ⟨iff_of_true (tr _).1 (tr _).1,iff_of_true (tr _).2 (tr _).2⟩
      have g : r < x := by
        rcases Nat.eq_or_lt_of_le (pathLimit u.2.1) with z|z
        · subst x;exact False.elim (Nat.ne_of_lt (insideRank v.2.1 (memLast ..) e) t.2.1)
        exact z
      have eq (j) (a : x ≤ j) : ∀ k, uncover T h r k j = T k j :=
        fun k => (afterRoot g k j a).symm
      simp only [TailSame,TailFalls,eq x (Nat.le_refl x),eq y (Nat.le_of_lt e),iff_self,and_self]
    intro x y u v t
    rcases Nat.eq_or_lt_of_le (pathLimit t.1) with z|e
    · subst y
      simp only [Same,lexIrrefl,iff_self,and_self]
    have g : r < x := by
      rcases Nat.eq_or_lt_of_le (pathLimit u.2.1) with z|z
      · subst x;exact False.elim (Nat.ne_of_lt (insideRank v.2.1 (memLast ..) e) t.2.1)
      exact z
    have ag := afterRoot (T:=T) (h:=h) g
    simp only [Same,view,uncover,ag.blocks (Nat.le_refl x),ag.blocks (Nat.le_of_lt e),iff_self,and_self]
  rw [uncoverSup (show i+1 ≤ h by omega)]
  exact c.transmit f

theorem uncoverShape (p : 0 < h) (f : Shape E T r) : Shape E (uncover T h r) r := by
  have q := uncoverSup (r:=r) (E:=E) (T:=T) (i:=1) (h:=h) p
  constructor
  · rw [q];exact f.span
  · rw [q];exact f.tree
  intro x y c b e
  rw [q] at c;rw [uncoverKey p]
  apply f.up c b
  simpa only [Edge,segment,uncoverPath (show 1 ≤ h from p)] using e

theorem uncoverStage (f : Stage Real.geometryOnly E T a h r) :
    Stage Real.geometryOnly E (uncover T h r) a h r := by
  refine ⟨unveilPlain f.origin,unveilStock f.bound,f.pad.unveilBlank,f.fit,f.low,f.high,
    ⟨fun j l => (uncoverLow l).trans (f.positive.base j l),?_⟩,?_,
    fun i p l => uncoverLaw l (f.laws i p l),fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
  · intro j l x d e g
    rw [uncoverLow l]
    apply f.positive.interior j l x d e
    simpa only [gate,uncoverKey l,uncoverPath (Nat.le_of_lt l)] using g
  intro x y p q e same
  have l : 1 ≤ h := f.low
  rw [uncoverSup l] at p q
  simp only [past,uncoverPath l] at same
  have t := belowRoot p q e same
  have u := afterRoot (h:=h) (T:=T) t
  simpa only [uncover,body,← u.blocks (Nat.le_refl x),← u.blocks (Nat.le_of_lt e)]
    using f.sorted p q e same

#print axioms uncoverLaw
#print axioms uncoverStage
end IHMS2.Marked
