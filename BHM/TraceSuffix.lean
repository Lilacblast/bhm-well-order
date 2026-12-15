import BHM.Kept

namespace IHMS2.Copies
open Columns Spine Field Letter Marked
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

/-- Suffixes at different addresses have different lengths. -/
theorem shortSide (l : n < b) : MatLT (cols N 0 n) (cols M 0 b) ↔
    ¬ ∃ i j, i < n ∧ First M N i j := by
  constructor
  · rintro e ⟨i,j,a,f⟩
    exact matAsym e (firstAt f (Nat.lt_trans a l) a)
  intro e
  rcases splitWords M N n with u|⟨i,g,j,f|f⟩
  · exact prefixLen l u.flip
  · exact False.elim (e ⟨_,_,g,f⟩)
  exact firstAt f g (Nat.lt_trans g l)

theorem suffixTrace (g : ∀ x, x < w → Solid M x) (l : r < p) (b : p < w)
    (m : Mate M h r p) :
    ConeLT M h (w - ·) p r ↔ ¬Loss (trace M h r) (trace M h p) (w-p) := by
  have u := m.ready (g p b) l
  have sign := alignedTrace (n:=w-p) u.ahead.flip
    (fun i v => spliceValid (g _ b) u (g _ (by omega))) (fun _ v => g _ (by omega))
  rw [spliceTrace u,spliceDrop] at sign
  have eq : drop (drop M r) (p-r) = drop M p := by
    funext j i;simp [drop,← Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt l)]
  have ct := commonTarget (n:=w-p) (b:=w-r) (candidateOfPath u.link l).2
  rw [eq] at ct
  rw [ConeLT,← ct,sign,shortSide (by omega)]

theorem SameUntil.mate (e : SameUntil M N w) (l : y < w) :
    Mate M k x y ↔ Mate N k x y := by
  have o : Ahead M N w 0 := ⟨e,fun _ a => by omega⟩
  exact o.mate (.inl l)

theorem SameUntil.level (e : SameUntil M N w) (s : ∀ p, Solid M p) (l : y < w) :
    Mate M k x y ↔ SameLevel N k x y := by
  rw [e.mate l]
  refine ⟨fun a => ?_,fun a => ⟨⟨a.1,a.dadEq⟩⟩⟩
  have g := (e.solid l (s _)).canon k
  have b := a.chain.rank g
  refine ⟨a.chain.1,b,?_⟩
  intro z n t
  rw [b]
  exact (noDip g n t a.chain.2).1

theorem SameUntil.sign (e : SameUntil M N w) (s : ∀ p, Solid M p)
    (l : x < y) (b : y < w) (m : Mate M h x y) :
    ConeLT N h (w - ·) y x ↔ ¬Loss (trace M h x) (trace M h y) (w-y) := by
  rw [suffixTrace (fun _ t => e.solid t (s _)) l b ((e.mate b).mp m)]
  have fx : Twin (trace M h x) (trace N h x) (w-y) := fun _ v => traceEq e (by omega)
  have fy : Twin (trace M h y) (trace N h y) (w-y) := fun _ v => traceEq e (by omega)
  exact ⟨fun a t => a (t.switch fx fy),fun a t => a (t.switch fx.flip fy.flip)⟩

#print axioms SameUntil.sign
end IHMS2.Copies
