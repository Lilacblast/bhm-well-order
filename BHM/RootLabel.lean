import BHM.WorldRoutes

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {T : Canvas} {x y z w h i k j m n : Nat} {a b : Rank} {A : Group}

abbrev Label (m : Nat) := {t : Text // t.length ≤ m}
def smaller (p q : Label m) := side.lt p.val q.val

theorem labelsWell (m) : WellFounded (@smaller m) := by
  constructor;intro x
  apply Classical.byContradiction;intro bad
  let B := fun t : Text => ∃ p : Label m, p.val = t ∧ ¬ Acc smaller p
  obtain ⟨_,⟨p,rfl,f⟩,e⟩ := side.minimum (P:=B) (small m)
    (by rintro _ ⟨z,rfl,_⟩;exact z.property) ⟨_,x,rfl,bad⟩
  apply f;constructor;intro y l
  exact Classical.byContradiction fun no => side.rev.mpr l (e _ ⟨_,rfl,no⟩)

theorem takeWeak {v w : Text} (p : side.lt v w) (m) :
    side.le (v.take m) (w.take m) := by
  induction m generalizing v w with
  | zero => exact .inl rfl
  | succ m ih =>
    cases v with
    | nil =>
      cases w with
      | nil => exact .inl rfl
      | cons => exact .inr trivial
    | cons x v =>
      cases w with
      | nil => exact False.elim p
      | cons y w =>
        rcases p with e|⟨e,f⟩
        · exact .inr (.inl e)
        exact alphabet.cons (.inl e) (ih f)

noncomputable def label (m : Nat) (P : Site) : Label m :=
  ⟨(token P).val.take m,by rw [List.length_take];exact Nat.min_le_left ..⟩

noncomputable def colors (m : Nat) : Coloring ord (Label m) where
  tag := label m
  lt := smaller
  wf := labelsWell m
  desc := by
    intro P Q l
    rcases takeWeak (side.rev.mp (show ¬side.le (token P).val (token Q).val from l)) m with e|e
    · exact .inl (Subtype.ext e.symm)
    exact .inr e

def column (P : Site) (j : Nat) := P.T j P.r

theorem takeLine {f g : Nat → Cell} (d : m ≤ n) (v : ∀ j, i ≤ j → j < i+m → f j = g j) :
    (line f i n).take m = line g i m := by
  induction m generalizing i n with
  | zero => rfl
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [line,line,List.take_succ_cons,v i (by omega) (by omega),ih (by omega) (by
        intro j a b; exact v j (by omega) (by omega))]

theorem Geometry.shell (d : Geometry h P) (width : P.E.m = m) :
    (label m P).val = line (column P) 0 m := by
  obtain ⟨u,p,s⟩ := d.get
  have l := s.mass (p.active.lower (show 1 ≤ h from p.low))
  change (token P).val.take m = _
  rw [d.tokenEq,value,cone,← width]
  apply takeLine (Nat.le_mul_of_pos_left _ l)
  intro j _ hi
  rw [Nat.mod_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega)]
  simp [field,column]

theorem toZero {c : Cell} (e : render u c = .num 0) : c = num 0 := by
  cases c <;> simp_all [render]

theorem Geometry.pad (d : Geometry h P) (hi : P.E.m ≤ j) (x) : P.T j x = num 0 := by
  obtain ⟨_,p,_⟩ := d.get
  exact toZero (p.pad x j hi)

theorem Geometry.base (d : Geometry h P) (l : j < h) : column P j = num 0 := by
  obtain ⟨_,p,_⟩ := d.get
  exact toZero (p.positive.base j l)

theorem lineEq {f g : Nat → Cell} (e : line f i n = line g i n)
    (lo : i ≤ j) (hi : j < i+n) : f j = g j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [line,line,List.cons.injEq] at e
    rcases Nat.eq_or_lt_of_le lo with rfl|l
    · exact e.1
    exact ih e.2 l (by omega)

theorem labelEq (d : Geometry h P) (e : Geometry k Q) (m1 : P.E.m = m) (m2 : Q.E.m = m) :
    label m P = label m Q ↔ column P = column Q := by
  constructor
  · intro eq
    have s := congrArg Subtype.val eq
    rw [d.shell m1,e.shell m2] at s
    funext j
    by_cases l : j < m
    · exact lineEq s (by omega) (by omega)
    exact (d.pad (j:=j) (by omega) P.r).trans (e.pad (j:=j) (by omega) Q.r).symm
  intro v;apply Subtype.ext;rw [d.shell m1,e.shell m2,v]

theorem lineLess {f g : Nat → Cell} (lo : i ≤ j) (hi : j < i+n)
    (same : ∀ t, i ≤ t → t < j → f t = g t)
    (small : earlierCell (f j) (g j)) : side.lt (line f i n) (line g i n) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [line,line]
    rcases Nat.eq_or_lt_of_le lo with rfl|l
    · exact .inl small
    exact .inr ⟨same i (by omega) l,ih l (by omega) fun _ u => same _ (by omega)⟩

theorem labelLess (d : Geometry h P) (e : Geometry k Q) (m1 : P.E.m = m) (m2 : Q.E.m = m)
    (same : ∀ t, t < j → column P t = column Q t)
    (small : earlierCell (column P j) (column Q j)) : smaller (label m P) (label m Q) := by
  have l : j < m := by
    by_cases z : j < m
    · exact z
    exfalso;apply alphabet.irr (column P j)
    have eq : column P j = column Q j :=
      (d.pad (by omega) _).trans (e.pad (by omega) _).symm
    rwa [← eq] at small
  unfold smaller;rw [d.shell m1,e.shell m2]
  exact lineLess (Nat.zero_le _) (by omega) (fun _ _ => same _) small

theorem Draw.column (d : Draw h (P.atPos x) Q) (l : h ≤ j) :
    Real.column Q j = P.T j x := by
  obtain ⟨_,a,e⟩ := d
  unfold Real.column;rw [e.root];exact (e.highField e.active l).symm

theorem Draw.width (d : Draw h (P.atPos x) Q) : Q.E.m = P.E.m := by
  obtain ⟨_,a,e⟩ := d;rw [e.layout];rfl

theorem colsNum (p : cols T h x = n+1) : T h x = num n := by
  unfold cols at p
  cases e : T h x <;> simp_all

theorem byNumber (p : 0 < cols T h x) : ∃ n, T h x = num n := by
  exact ⟨cols T h x - 1,colsNum (by omega)⟩

theorem sameNum (e : SameLevel (cols T) h x y) (p : 0 < cols T h x) :
    T h x = T h y := by
  exact (colsNum (x:=x) (n:=cols T h x - 1) (T:=T) (h:=h) (by omega)).trans
    (colsNum (by have := e.2.1;omega)).symm

/-- Only the color used in the gap argument is shortened.
All token comparisons continue to use the full column and the full suffix. -/
noncomputable def shade (m h : Nat) (P : Site) : Label m :=
  ⟨(token P).val.take (min (h+1) m),by rw [List.length_take];omega⟩

noncomputable def bands (m h : Nat) : Coloring ord (Label m) where
  tag := shade m h
  lt := smaller
  wf := labelsWell m
  desc := by
    intro P Q l
    rcases takeWeak (side.rev.mp (show ¬side.le (token P).val (token Q).val from l))
        (min (h+1) m) with e|e
    · exact .inl (Subtype.ext e.symm)
    exact .inr e

theorem Geometry.shadeEq (d : Geometry h P) (w : P.E.m = m) :
    (shade m h P).val = line (column P) 0 (min (h+1) m) := by
  obtain ⟨u,p,s⟩ := d.get
  have l := s.mass (p.active.lower (show 1 ≤ h from p.low))
  change (token P).val.take _ = _
  rw [d.tokenEq,value,cone,← w]
  apply takeLine (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_mul_of_pos_left _ l))
  intro j _ hi
  rw [Nat.mod_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega)]
  simp [field,column]

theorem shadeField (d : Geometry h P) (e : Geometry h Q) (w : P.E.m = m) (u : Q.E.m = m)
    (s : shade m h P = shade m h Q) : column P h = column Q h := by
  by_cases l : h < m
  · have t := congrArg Subtype.val s
    rw [d.shadeEq w,e.shadeEq u] at t
    exact lineEq t (by omega) (by omega)
  exact (d.pad (by omega) _).trans (e.pad (by omega) _).symm

theorem reindexShade {f g : Nat → Cell} (e : ∀ j, i ≤ j → j < i+n → f j = g j) :
    line f i n = line g i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [line,line,e i (by omega) (by omega)]
    exact congrArg _ (ih (i:=i+1) (fun _ a b => e _ (by omega) (by omega)))

theorem Step.keep (d : Step h P Q) (w : P.E.m = m) (p : 0 < cols P.T h P.r) :
    shade m h Q = shade m h P := by
  obtain ⟨s,x,⟨⟨_,_,t⟩,_⟩,q⟩ := d
  apply Subtype.ext
  rw [q.1.geo.shadeEq (q.width.trans w),s.geo.shadeEq w]
  apply reindexShade
  intro j _ l
  rcases Nat.lt_or_eq_of_le (show j ≤ h by omega) with a|rfl
  · exact (q.1.geo.base a).trans (s.geo.base a).symm
  exact (q.column (Nat.le_refl _)).trans (sameNum t.1 p).symm

#print axioms bands
#print axioms Step.keep
end IHMS2.Real
