import BHM.Roots

/- The native BHM formulas. The address row belongs only to the proof.
   k is the copy number, starting at one. -/
namespace BHM
open IHMS2 IHMS2.Columns IHMS2.Copies
variable {M Y : Rows} {a b h p n s x y r k j v w : Nat}

def ascending (Y : Rows) (h p s r j x : Nat) :=
  ∃ z ∈ roots Y h p s, r ≤ z ∧ z ∈ path Y (j+1) x

open Classical in
noncomputable def copy (Y : Rows) (h p s r k : Nat) : Rows := fun j i =>
  Y j (r+i) + if ascending Y h p s r j (r+i)
    then k * (if j < h then Y j p - Y j r else 0) else 0

noncomputable def expansionAppend (Y : Rows) (h p s r : Nat) :=
  cols Y 0 p ++ cols (copy Y h p s r 1) 0 (p-r+1)

noncomputable def expansion (Y : Rows) (h p s r n : Nat) :=
  cols Y 0 p ++ cols (fun j i => copy Y h p s r (i/(p-r)+1) j (i%(p-r))) 0 (n*(p-r))

def fails (Y : Rows) (h p s r : Nat) :=
  MatLT (expansionAppend Y h p s r) (expansionAppend Y h p s s)

open Classical in
noncomputable def scan (f : Nat → Prop) (current : Nat) : List Nat → Nat
  | [] => current
  | r::rs => if f r then current else scan f r rs

def Pick (Y : Rows) (h p s r : Nat) :=
  ∃ rs, roots Y h p s = s::rs ∧ r = scan (fails Y h p s) s rs

theorem Indexed.asc (o : Indexed M Y p) (g : Solid M p) (e : dad Y h p = some s)
    (l : x ≤ p) :
    Extrinsic M (h+1) p s r (j+1) x ↔ ascending Y h p s r j x := by
  unfold Extrinsic ascending
  simp only [← o.rootList g e,bhRootsMem,o.path l (j+1)]

theorem Indexed.copyCell (o : Indexed M Y p) (g : Solid M p) (e : dad Y h p = some s)
    (m : Tmp M (h+1) p s r) (k j i) (l : r+i ≤ p) :
    getBx M (h+1) p s r k (j+1) i = copy Y h p s r k j i := by
  have d := (o.parent (Nat.le_refl _) _).trans e
  have deltaEq : programDelta M (h+1) p r (j+1) = if j < h then Y j p - Y j r else 0 := by
    rcases Nat.lt_trichotomy j h with a|a|a
    · simp [programDelta,a,o.data _ (Nat.le_refl _),o.data r (by omega)]
    · subst j
      simp [programDelta,zeroDelta (g.canon _) d m]
    simp [programDelta,Nat.not_lt_of_ge (Nat.le_of_lt a),Nat.ne_of_gt a]
  unfold copy getBx
  rw [o.data _ l,deltaEq]
  split
  next t => rw [if_pos ((o.asc g e l).mp t)]
  next t => rw [if_neg (mt (o.asc g e l).mpr t)]

theorem Indexed.trial (o : Indexed M Y p) (g : Solid M p) (e : dad Y h p = some s)
    (m : Tmp M (h+1) p s r) :
    number 0 (expansionAppend Y h p s r) = Copies.trial M (h+1) p r := by
  have d := (o.parent (Nat.le_refl _) _).trans e
  have rp := (m.candidate (g.canon _) d).1
  rw [expansionAppend,number_append,colsSize,Nat.zero_add,o.prefix (by omega : p ≤ p+1),
    ← actualTrial (g.canon _) d m]
  refine congrArg (cols M 0 p ++ ·) (number_cols _ _ _ _ _ ?_ ?_)
  · intro x l
    rw [Nat.zero_add]
    have yes : Extrinsic M (h+1) p s r 0 (r+x) := by
      refine ⟨r,m,Nat.le_refl _,(rankIff (M:=M) (j:=0) (x:=r)).mpr ⟨by simp [Copies.path];omega,?_⟩⟩
      intro z q b
      have := pathLimit q
      rw [o.base z (by omega),o.base r (by omega)]
      exact b
    rw [getBx,if_pos yes,programDelta,if_pos (Nat.zero_lt_succ h),
      o.base _ (by omega),o.base _ (by omega),o.base _ (by omega)]
    omega
  intro x l j
  rw [Nat.zero_add]
  exact o.copyCell g e m _ _ _ (by omega)

theorem Indexed.expands (o : Indexed M Y p) (g : Solid M p) (e : dad Y h p = some s)
    (m : Tmp M (h+1) p s r) (n) :
    number 0 (expansion Y h p s r n) = output M (h+1) p s r n := by
  have d := (o.parent (Nat.le_refl _) _).trans e
  have rp := (m.candidate (g.canon _) d).1
  rw [expansion,number_append,colsSize,Nat.zero_add,o.prefix (by omega : p ≤ p+1),output]
  refine congrArg (cols M 0 p ++ ·) (number_cols _ _ _ _ _ ?_ ?_)
  · intro x _
    rw [Nat.zero_add]
    have fit := Nat.mod_lt x (Nat.sub_pos_of_lt rp)
    have yes : Extrinsic M (h+1) p s r 0 (r+x%(p-r)) := by
      refine ⟨r,m,Nat.le_refl _,(rankIff (M:=M) (j:=0) (x:=r)).mpr ⟨by simp [Copies.path];omega,?_⟩⟩
      intro z q b
      have := pathLimit q
      rw [o.base z (by omega),o.base r (by omega)]
      exact b
    rw [blockStream,getBx,if_pos yes,programDelta,if_pos (Nat.zero_lt_succ h),
      o.base _ (by omega),o.base _ (by omega),o.base _ (by omega),
      Nat.add_mul,Nat.one_mul]
    have := Nat.div_add_mod' x (p-r)
    omega
  intro x _ j
  rw [Nat.zero_add]
  have := Nat.mod_lt x (Nat.sub_pos_of_lt rp)
  exact o.copyCell g e m _ _ _ (by omega)

#print axioms Indexed.trial
#print axioms Indexed.expands
end BHM
