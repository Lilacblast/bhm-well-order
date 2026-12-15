import BHM.SiblingPanels
import IHMS2.SecondColumn

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {T : Canvas} {x y z w h i k j m n : Nat} {a b : Rank} {A : Group}

open Spine

variable {E : Layout} {M : Rows} {s : Stamp}

def ZeroRoot (E : Layout) (M : Rows) (x : Nat) := x < E.n ∧ M 0 x = 0

theorem initialZero (g : BSource M E.n E.len) (u : 0 < E.n) : ZeroRoot E M 0 := by
  refine ⟨u,?_⟩
  have p := g.canon 0 u 0 0 (Nat.le_refl _)
  cases e : dad M 0 0 with
  | none => rw [e] at p;exact p
  | some t => exact False.elim (Nat.not_lt_zero _ (dadPath e).2)

theorem zeroPast (z : M 0 x = 0) : past (keys (encode M)) 1 x = [] := by
  unfold past;rw [encodePath];change past M 1 x = []
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v e
  have d := pastMem.mp e
  exact Nat.not_lt_zero _ (z ▸ insideRank d.1 (memLast _ _ _) d.2)

theorem rootStart (g : BSource M E.n E.len) (p : blank (encode M) E.m)
    (d : 0 < E.m) (t : ZeroRoot E M x) (a) : Start (source E M a x) := by
  apply Ev.of;intro u
  have z := initialStage (D:=geometryOnly) (a:=floor u a) g p d t.1 t.2
  exact ⟨z.origin,z.bound,p,d,z.active,z.sorted,shapeSource g _⟩

theorem zeroPanel (g : BSource M E.n E.len) (p : blank (encode M) E.m)
    (d : 0 < E.m) (a) : Panel (source E M a 0) (ZeroRoot E M) E.n := by
  refine ⟨d,fun x z => g.sizes.bound x z.1,?_,?_⟩
  · intro x v l
    exact ⟨l,Nat.eq_zero_of_le_zero (Nat.le_trans (g.sizes.outside x v.1 l) (Nat.le_of_eq v.2))⟩
  intro x y v w lt
  apply leftOrder
  change ¬ side.lt (value (source E M a x)) (value (source E M a y))
  obtain ⟨u,e⟩ := (reading (value (source E M a x)) (value (source E M a y))).get
  rw [← e.1,paintValue,paintValue]
  exact rawSiblings g p d lt w.1 ((zeroPast v.2).trans (zeroPast w.2).symm)

noncomputable def columns (M : Rows) (m n) := span (original M) m 0 n

theorem forestPieces (g : BSource M E.n E.len) (p : blank (encode M) E.m)
    (d : 0 < E.m) (a) :
    ∃ xs, Batch E.m 0 a xs ∧ Seq.Nonincreasing orderSite xs ∧
    (∀ P ∈ xs, ∃ x, P = source E M a x) ∧ stack xs = columns M E.m E.n := by
  obtain ⟨xs,mem,v,e⟩ := (zeroPanel g p d a).blocks (i:=0) (k:=E.n)
    (by omega) (initialZero g)
  refine ⟨xs,?_,v,?_,e⟩
  · rintro Q q
    obtain ⟨x,_,z,rfl⟩ := mem _ q
    exact ⟨⟨rootStart g p d z a,rfl,congrArg num z.2⟩,.inl rfl⟩
  rintro Q q
  obtain ⟨x,_,_,rfl⟩ := mem _ q
  exact ⟨x,rfl⟩

theorem forest (g : BSource M E.n E.len) (p : blank (encode M) E.m)
    (d : 0 < E.m) (f : First a s b) :
    ∃ xs, Batch E.m 0 a xs ∧ stack xs = columns M E.m E.n ∧
      (∀ Q ∈ xs.map (firstTree s b), Actual E.m 1 Q) ∧
      Seq.Nonincreasing ord (xs.map (firstTree s b)) := by
  obtain ⟨xs,t,v,mem,k⟩ := forestPieces g p d a
  refine ⟨xs,t,k,?_,f.sorted t v⟩
  intro Q e
  obtain ⟨P,h,rfl⟩ := List.mem_map.mp e
  have l := f.draw (t P h)
  obtain ⟨x,rfl⟩ := mem _ h
  exact ⟨l.1,E,M,a,l.2.choose,x,rfl,g,p,l.2.choose_spec⟩

def Table (m : Nat) (t : Text) :=
  ∃ (E : Layout) (M : Rows), E.m = m ∧ BSource M E.n E.len ∧
    blank (encode M) E.m ∧ t = columns M E.m E.n

theorem tableWell (d : 0 < m) : Well side.le (Table m) := by
  obtain ⟨a,s,b,k,_⟩ := firstAbove (fun _ => zeroRank)
  intro f v bad
  have ex (i) : ∃ xs, Batch m 0 a xs ∧ stack xs = f i ∧
      (∀ Q ∈ xs.map (firstTree s b), Actual m 1 Q) ∧
      Seq.Nonincreasing ord (xs.map (firstTree s b)) := by
    obtain ⟨E,M,w,g,p,r⟩ := v i
    rw [← w,r];exact forest g p (w.symm ▸ d) k
  let xs i := (ex i).choose
  have parts (i) := (ex i).choose_spec
  apply Seq.words ord (fun _ _ _ u t => scale.trans u t) (fun i => (xs i).map (firstTree s b))
    (fun i => (parts i).2.2.2)
  · apply (sound m 1 (Nat.lt_succ_self _) d).mono
    rintro P ⟨i,e⟩;exact (parts i).2.2.1 _ e
  intro i j l u
  apply bad _ _ l
  rw [← (parts i).2.1,← (parts j).2.1]
  exact k.reflect (parts i).1 (parts j).1 u

#print axioms forest
#print axioms tableWell
end IHMS2.Real
