import BHM.SourceSequence

namespace IHMS2.Copies
open Columns Spine

variable {M N : Rows} {r d h i j x y z u p w : Nat}

@[simp] theorem colsSize (M : Rows) (i n : Nat) : (cols M i n).length = n := by
  simp [cols]

theorem colsRead (M : Rows) {i w} (l : i < w) (j : Nat) :
    rows (cols M 0 w) j i = M j i := by
  have e : i < (cols M 0 w).length := by simpa using l
  simp [rows,List.getElem?_eq_getElem e,cols,l]

theorem SameUntil.flip (e : SameUntil M N w) : SameUntil N M w :=
  fun i l j => (e i l j).symm

theorem SameUntil.dadEq (e : SameUntil M N w) (l : p < w) (j : Nat) :
    dad M j p = dad N j p := by
  rw [dad,dad,pathEq (R:=M) (S:=N) (fun u _ v a => e v (Nat.lt_of_le_of_lt a l) u)]

/-- Canonical depths, without an ordering restriction on upper labels. -/
structure Solid (M : Rows) (p : Nat) : Prop where
  canon : ∀ j, Canonical M j p

theorem Solid.shorter (s : Solid M p) (l : y ≤ p) : Solid M y :=
  ⟨fun j x e => s.canon j x (Nat.le_trans e l)⟩

theorem SameUntil.solid (e : SameUntil M N w) (l : p < w) (s : Solid M p) : Solid N p := by
  constructor
  intro j x b
  have f := Nat.lt_of_le_of_lt b l
  rw [← e _ f,← e.dadEq f,s.canon j x b]
  cases a : dad M j x with
  | none => rfl
  | some u => simp [e u (Nat.lt_trans (dadPath a).2 f)]



theorem rankIff : x ∈ path M (j+1) y ↔ x ∈ path M j y ∧
    ∀ z ∈ path M j y, x < z → M j x < M j z := by
  refine ⟨fun m => ⟨mem_of_records m,fun _ a => insideRank m a⟩,?_⟩
  rintro ⟨m,l⟩
  obtain ⟨t,e⟩ := before m
  have pw := ordered M j y
  rw [e,List.pairwise_append] at pw
  have high : Above (M j) (M j x) t := by
    intro z a
    exact l z (e.symm ▸ List.mem_append_right _ a) (pw.2.2 _ (memLast _ _ _) _ a)
  rw [path,e,pathEnd M j x,List.append_assoc,List.singleton_append,survive _ _ high]
  have a := memLast M (j+1) x
  rw [path,pathEnd M j x] at a
  exact List.mem_append_left _ a

theorem SameUntil.pathAt (e : SameUntil M N d) (l : x < d) (j : Nat) :
    path M j x = path N j x :=
  pathEq (fun a _ v q => e v (Nat.lt_of_le_of_lt q l) a)

/-- A local insertion. No assumptions of canonical depth, legality or
standardness are imposed on the continuation after r. -/
structure Insert (M N : Rows) (r d h : Nat) : Prop where
  pos : 0 < d
  pre : SameUntil M N r
  root : ∀ j, j ≤ h → M j r = N j r
  link : r ∈ path N h (r+d)
  floor : ∀ z ∈ path N h (r+d), r ≤ z → N h r ≤ N h z
  write : ∀ j x, r ≤ x → N j (x+d) =
    M j x + if j < h ∧ r ∈ path M (j+1) x then N j (r+d) - M j r else 0

namespace Insert

variable (a : Insert M N r d h)
include a

theorem anchor (l : j < h) : M j r < N j (r+d) := by
  rw [a.root _ (Nat.le_of_lt l)]
  exact insideRank (priorRows a.link l) (memLast _ _ _) (Nat.lt_add_of_pos_right a.pos)

theorem low (l : j < h) (m : x ∈ path N j (r+d)) (e : r < x) :
    N j r < N j x := insideRank (priorRows a.link l) m e

theorem center (l : j ≤ h) (m : x ∈ path N j (r+d)) (e : r ≤ x) :
    M j r ≤ N j x := by
  rw [a.root _ l]
  rcases Nat.lt_or_eq_of_le l with lt|lt
  · rcases Nat.lt_or_eq_of_le e with v|v
    · exact Nat.le_of_lt (a.low lt m v)
    rw [v];exact Nat.le_refl _
  subst j;exact a.floor _ m e

theorem up (l : r ≤ x) (j : Nat) : M j x ≤ N j (x+d) := by
  rw [a.write _ _ l];omega

theorem off (l : r ≤ x) (z : r ∉ path M (j+1) x) :
    N j (x+d) = M j x := by simp [a.write _ _ l,z]

theorem top (l : r ≤ x) (b : h ≤ j) :
    N j (x+d) = M j x := by simp [a.write _ _ l,Nat.not_lt_of_ge b]

theorem on (l : j < h) (m : r ∈ path M (j+1) x) :
    N j (x+d) = M j x + (N j (r+d)-M j r) := by
  simp [a.write _ _ (pathLimit m),l,m]

theorem carry (m : x ∈ path M (j+1) y) (l : r ≤ x)
    (b : z ∈ path M j y) (g : x < z) : N j (x+d) < N j (z+d) := by
  have rz := Nat.le_trans l (Nat.le_of_lt g)
  have lo := insideRank m b g
  by_cases t : r ∈ path M (j+1) x
  · have k := retainedAlong (transit t m) b rz
    rw [a.write _ _ l,a.write _ _ rz]
    simp [t,k,lo]
  rw [a.off l t]
  exact Nat.lt_of_lt_of_le lo (a.up rz _)

theorem reflect (m : x ∈ path M j y) (l : r ≤ x)
    (b : z ∈ path M j y) (g : x < z) (less : N j (x+d) < N j (z+d)) :
    M j x < M j z := by
  have rz := Nat.le_trans l (Nat.le_of_lt g)
  by_cases k : r ∈ path M (j+1) z
  · have t := retainedAlong k (comparable m b (Nat.le_of_lt g)) l
    rw [a.write _ _ l,a.write _ _ rz] at less
    simpa [t,k] using less
  rw [a.off rz k] at less
  exact Nat.lt_of_le_of_lt (a.up l _) less

theorem inner (l : r ≤ x) (j : Nat) :
    x+d ∈ path N j (y+d) ↔ x ∈ path M j y := by
  induction j generalizing x with
  | zero => simp [path];omega
  | succ j ih =>
    rw [rankIff,rankIff,ih l]
    constructor
    · intro ⟨m,lt⟩
      refine ⟨m,fun z e g => a.reflect m l e g (lt _ ?_ (by omega))⟩
      exact (ih (x:=z) (by omega)).mpr e
    intro ⟨m,lt⟩
    refine ⟨m,?_⟩
    intro z e g
    have zr : r ≤ z-d := by omega
    have ze : z = z-d+d := by omega
    rw [ze] at e ⊢
    exact a.carry (rankIff.mpr ⟨m,lt⟩) l ((ih zr).mp e) (by omega)

#print axioms inner

theorem middle (b : r ≤ y) (l : r ≤ x) (u : x < r+d) (j : Nat) :
    x ∈ path N j (y+d) ↔ j ≤ h ∧ x ∈ path N j (r+d) ∧ r ∈ path M j y := by
  induction j with
  | zero => simp [path];omega
  | succ j ih =>
    constructor
    · intro m
      obtain ⟨jh,mid,old⟩ := ih.mp (mem_of_records m)
      have jl : j < h := by
        rcases Nat.lt_or_eq_of_le jh with t|t
        · exact t
        have below := insideRank m ((a.inner (Nat.le_refl _) _).mpr old) u
        rw [a.top (Nat.le_refl _) (Nat.le_of_eq t.symm)] at below
        exact False.elim (Nat.not_lt_of_le (a.center jh mid l) below)
      refine ⟨jl,retainedAlong m ((a.inner (Nat.le_refl _) _).mpr old)
        (Nat.le_of_lt u),rankIff.mpr ⟨old,?_⟩⟩
      intro z n rz
      have high := insideRank m ((a.inner (Nat.le_of_lt rz) _).mpr n) (by omega)
      by_cases f : r ∈ path M (j+1) z
      · exact insideRank f (memLast M _ _) rz
      rw [a.off (Nat.le_of_lt rz) f] at high
      exact Nat.lt_of_le_of_lt (a.center jh mid l) high
    rintro ⟨_,mid,f⟩
    exact transit mid ((a.inner (Nat.le_refl _) _).mpr f)

theorem outside (b : r ≤ y) (l : x < r) (j : Nat) :
    x ∈ path N j (y+d) ↔ x ∈ path M j y := by
  induction j generalizing x with
  | zero => simp [path];omega
  | succ j ih =>
    constructor
    · intro m
      refine rankIff.mpr ⟨(ih l).mp (mem_of_records m),?_⟩
      intro z n xz
      rcases Nat.lt_or_ge z r with zr|zr
      · rw [a.pre _ l,a.pre _ zr]
        exact insideRank m ((ih zr).mpr n) xz
      have le : M j x < N j (z+d) := by
        rw [a.pre _ l];exact insideRank m ((a.inner zr _).mpr n) (by omega)
      by_cases f : r ∈ path M (j+1) z
      · by_cases low : j < h
        · have mr : r ∈ path M j y := transit (mem_of_records f) n
          have t : r ∈ path N j (y+d) :=
            (a.middle b (Nat.le_refl r) (Nat.lt_add_of_pos_right a.pos) j).mpr
              ⟨Nat.le_of_lt low,priorRows a.link (Nat.le_of_lt low),mr⟩
          have val := insideRank m t l
          rw [← a.pre _ l,← a.root _ (Nat.le_of_lt low)] at val
          rcases Nat.lt_or_eq_of_le zr with lt|eq
          · exact Nat.lt_trans val (insideRank f (memLast M _ _) lt)
          rw [← eq];exact val
        rw [a.top zr (Nat.le_of_not_gt low)] at le;exact le
      rw [a.off zr f] at le;exact le
    intro m
    refine rankIff.mpr ⟨(ih l).mpr (mem_of_records m),?_⟩
    intro z n xz
    rw [← a.pre _ l]
    rcases Nat.lt_or_ge z r with zr|zr
    · rw [← a.pre _ zr];exact insideRank m ((ih zr).mp n) xz
    rcases Nat.lt_or_ge z (r+d) with zt|zt
    · obtain ⟨jh,mid,old⟩ := (a.middle b zr zt j).mp n
      exact Nat.lt_of_lt_of_le (insideRank m old l) (a.center jh mid zr)
    rw [show z = z-d+d by omega] at n ⊢
    exact Nat.lt_of_lt_of_le (insideRank m ((a.inner (by omega) _).mp n) (by omega))
      (a.up (by omega) j)

#print axioms middle
#print axioms outside
end Insert
end IHMS2.Copies
