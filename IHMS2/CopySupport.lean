import IHMS2.ParentPath

/- Index the bad block from zero. Path j uses rows strictly below j.
The path of the physical target t includes that target. All lists may
be cut at the copy root because earlier columns cannot affect which
later columns are right minima. -/
namespace IHMS2.Copies
open Spine

variable {X : Type}

theorem suffix (f : X → Nat) (p q : List X) :
    ∃ t, records f (p ++ q) = t ++ records f q := by
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons v p ih =>
    obtain ⟨t,e⟩ := ih
    rw [List.cons_append,records,e]
    split
    · exact ⟨v::t,rfl⟩
    exact ⟨t,rfl⟩

theorem retainsEnd (f : X → Nat) (p : List X) (v : X) :
    ∃ q, records f (p ++ [v]) = q ++ [v] := by
  obtain ⟨q,e⟩ := suffix f p [v]
  rw [singleton] at e
  exact ⟨_,e⟩

theorem retainedBefore (f : X → Nat) (p q : List X) (v : X)
    (missing : v ∉ p) (later : v ∉ q) (m : v ∈ records f (p ++ v::q)) :
    Above f (f v) q := by
  induction p with
  | nil =>
    exact (atRoot f v q later).mp m
  | cons a p ih =>
    rw [List.cons_append,records] at m
    have ms : v ≠ a ∧ v ∉ p := by simpa using missing
    apply ih ms.2
    split at m
    · exact (List.mem_cons.mp m).resolve_left ms.1
    exact m

theorem recordsSub {f : X → Nat} {p : List X} :
    (records f p).Sublist p := by
  induction p with
  | nil => exact .slnil
  | cons x p ih =>
    rw [records]
    split
    · exact .cons₂ x ih
    exact .cons x ih

abbrev Rows := Nat → Nat → Nat

def path (R : Rows) : Nat → Nat → List Nat
  | 0, x => List.range (x+1)
  | j+1, x => records (R j) (path R j x)

def Live (R : Rows) (j x : Nat) := 0 ∈ path R (j+1) x

instance (R : Rows) (j x : Nat) : Decidable (Live R j x) :=
  inferInstanceAs (Decidable (0 ∈ path R (j+1) x))

theorem last (R : Rows) (j x : Nat) : ∃ p, path R j x = p ++ [x] := by
  induction j with
  | zero => exact ⟨List.range x,List.range_succ⟩
  | succ j ih =>
    obtain ⟨p,e⟩ := ih
    rw [path,e]
    exact retainsEnd _ _ _

theorem memLast (R : Rows) (j x : Nat) : x ∈ path R j x := by
  obtain ⟨p,e⟩ := last R j x
  simp [e]

theorem ordered (R : Rows) (j x : Nat) : (path R j x).Pairwise (· < ·) := by
  induction j with
  | zero => exact List.pairwise_lt_range
  | succ j ih => exact ih.sublist recordsSub

theorem before {R : Rows} {j x v} (m : v ∈ path R j x) :
    ∃ l, path R j x = path R j v ++ l := by
  induction j with
  | zero =>
    have le : v < x+1 := List.mem_range.mp m
    refine ⟨(List.range (x-v)).map (fun k => v+1+k),?_⟩
    rw [path,path,← List.range_add]
    exact congrArg List.range (by omega)
  | succ j ih =>
    obtain ⟨l,e⟩ := ih (mem_of_records m)
    obtain ⟨p,u⟩ := last R j v
    rw [u,List.append_assoc,List.singleton_append] at e
    have pw := ordered R j x
    rw [e,List.pairwise_append,List.pairwise_cons] at pw
    have fst : v ∉ p := fun h =>
      Nat.lt_irrefl _ (pw.2.2 _ h v List.mem_cons_self)
    have snd : v ∉ l := fun h => Nat.lt_irrefl _ (pw.2.1.1 _ h)
    rw [path,e] at m
    refine ⟨records (R j) l,?_⟩
    rw [path,e,survive p v (retainedBefore _ _ _ _ fst snd m),path,u]

#print axioms before

theorem startZero {R : Rows} {j x} (p : 0 ∈ path R j x) :
    ∃ a, path R j x = 0::a := by
  have w := ordered R j x
  cases e : path R j x with
  | nil => rw [e] at p; contradiction
  | cons v a =>
    rw [e] at p w
    rcases List.mem_cons.mp p with rfl|h
    · exact ⟨a,rfl⟩
    exact False.elim (Nat.not_lt_zero _ ((List.pairwise_cons.mp w).1 _ h))

theorem livePath {R : Rows} {j x} (l : Live R j x) :
    ∃ a, path R j x = 0::a ∧ Above (R j) (R j 0) a := by
  obtain ⟨a,e⟩ := startZero (mem_of_records l)
  have w := ordered R j x
  change 0 ∈ records (R j) (path R j x) at l
  rw [e] at l w
  have n : 0 ∉ a := fun m => Nat.lt_irrefl _ ((List.pairwise_cons.mp w).1 _ m)
  exact ⟨a,e,(atRoot _ _ _ n).mp l⟩

theorem liveOfHead {R : Rows} {j x a} (e : path R j x = 0::a)
    (u : Above (R j) (R j 0) a) : Live R j x := by
  unfold Live
  rw [path,e,records,if_pos u]
  exact List.mem_cons_self

theorem activeBefore {R : Rows} {j x v} (l : Live R j x) (m : v ∈ path R j x) :
    Live R j v := by
  obtain ⟨a,e,h⟩ := livePath l
  obtain ⟨p,u⟩ := before m
  have f := memLast R j v
  cases t : path R j v with
  | nil => rw [t] at f; contradiction
  | cons z q =>
    rw [e,t,List.cons_append,List.cons.injEq] at u
    obtain ⟨rfl,rfl⟩ := u
    exact liveOfHead t (above_append.mp h).1

theorem activeAbove {R : Rows} {j x} (l : Live R j x) (nz : x ≠ 0) :
    R j 0 < R j x := by
  obtain ⟨a,e,h⟩ := livePath l
  have m := memLast R j x
  rw [e] at m
  exact h x ((List.mem_cons.mp m).resolve_left nz)

theorem hasExit {R : Rows} {j x a} (l : ¬ Live R j x) (e : path R j x = 0::a) :
    ∃ v ∈ a, R j v ≤ R j 0 ∧ ¬ Live R j v := by
  classical
  have w := ordered R j x
  rw [e] at w
  apply Classical.byContradiction
  intro no
  apply l
  apply liveOfHead e
  intro v mv
  apply Nat.lt_of_not_ge
  intro le
  exact no ⟨v,mv,le,fun t => Nat.not_le_of_lt
    (activeAbove t (Nat.ne_of_gt ((List.pairwise_cons.mp w).1 v mv))) le⟩

theorem startSplit {R : Rows} {j t} (l : Live R j t) (nz : t ≠ 0) :
    ∃ a, path R j t = (0::a) ++ [t] := by
  obtain ⟨b,e⟩ := last R j t
  have m : 0 ∈ path R j t := mem_of_records l
  rw [e] at m
  have w := ordered R j t
  rw [e,List.pairwise_append] at w
  have left := (List.mem_append.mp m).resolve_right (by simp [Ne.symm nz])
  cases b with
  | nil => contradiction
  | cons v a =>
    rcases List.mem_cons.mp left with q|q
    · exact ⟨a,by rw [e,q]⟩
    exact False.elim (Nat.not_lt_zero _ ((List.pairwise_cons.mp w.1).1 _ q))

#print axioms activeBefore
#print axioms hasExit

abbrev Position := Nat × Nat

def delta (R : Rows) (t j : Nat) := R j t - R j 0

def replica (R : Rows) (t j : Nat) (v : Position) :=
  R j v.2 + if Live R j v.2 then v.1 * delta R t j else 0

def image (k : Nat) (q : List Nat) : List Position := q.map (Prod.mk k)

def prior (q : List Nat) : Nat → List Position
  | 0 => []
  | k+1 => prior q k ++ image k q

def repeated (k : Nat) (q s : List Nat) := prior q k ++ image k s

theorem liveZero (R : Rows) (j : Nat) : Live R j 0 := memLast R _ _

theorem repActive {R : Rows} {j x} (t k : Nat) (l : Live R j x) :
    replica R t j (k,x) = R j x + k * delta R t j := by
  simp [replica,l]

theorem repNext {R : Rows} {j t} (l : Live R j t) (nz : t ≠ 0) (k) :
    replica R t j (k,t) = replica R t j (k+1,0) := by
  have big := activeAbove l nz
  rw [repActive _ _ l,repActive _ _ (liveZero _ _),Nat.succ_mul]
  unfold delta
  omega

theorem repRecords {R : Rows} {j x} (l : Live R j x) (t k : Nat) :
    records (replica R t j) (image k (path R j x)) = image k (path R (j+1) x) := by
  unfold image
  rw [← mapRecords]
  conv => rhs; rw [path]
  apply congrArg (List.map (Prod.mk k))
  apply recordsOn
  intro a ma b mb
  simp only [repActive _ _ (activeBefore l ma),repActive _ _ (activeBefore l mb)]
  omega

theorem repAbove {R : Rows} {j x} {a : List Nat} (l : Live R j x)
    (e : path R j x = 0::a) (t k : Nat) :
    Above (replica R t j) (replica R t j (k,0)) (image k a) := by
  intro v m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  have p := activeBefore l (v:=z) (by rw [e]; exact List.mem_cons_of_mem _ mz)
  have pw := ordered R j x
  rw [e] at pw
  have b := activeAbove p (Nat.ne_of_gt ((List.pairwise_cons.mp pw).1 _ mz))
  rw [repActive _ _ (liveZero _ _),repActive _ _ p]
  omega

theorem endSwap {f : X → Nat} {v z : X} (same : f v = f z)
    {p r : List X} (e : records f (p ++ [v]) = r ++ [v]) :
    records f (p ++ [z]) = r ++ [z] := by
  induction p generalizing r with
  | nil =>
    rw [List.nil_append,singleton] at e ⊢
    have emp : ([] : List X) = r := List.append_cancel_right e
    rw [← emp]; rfl
  | cons a p ih =>
    obtain ⟨q,g⟩ := retainsEnd f p v
    have j := ih g
    have t : Above f (f a) (p ++ [v]) ↔ Above f (f a) (p ++ [z]) := by
      rw [above_append,above_append]
      simp [Above,same]
    rw [List.cons_append,records,g] at e
    simp only [t] at e
    rw [List.cons_append,records,j]
    split at e
    · rename_i yes
      have eq : a::q = r := List.append_cancel_right e
      rw [if_pos yes,← eq]; rfl
    rename_i no
    have eq : q = r := List.append_cancel_right e
    rw [if_neg no,eq]

#print axioms repRecords
#print axioms endSwap

theorem attach {f : X → Nat} {p p' q q' : List X} {v : X}
    (a : records f (p ++ [v]) = p' ++ [v])
    (b : records f (v::q) = q') (h : Above f (f v) q) :
    records f (p ++ v::q) = p' ++ q' := by
  rw [survive _ _ h,a,List.append_assoc,← b,records,if_pos h]
  rfl

theorem priorEnd {R : Rows} {j t} (l : Live R j t) (nz : t ≠ 0)
    {q q'} (e : path R j t = q ++ [t]) (e' : path R (j+1) t = q' ++ [t]) (k) :
    records (replica R t j) (prior q k ++ [(k,0)]) = prior q' k ++ [(k,0)] := by
  obtain ⟨a,h⟩ := startSplit l nz
  have eq : q = 0::a := List.append_cancel_right (e.symm.trans h)
  subst q
  induction k with
  | zero => exact singleton _ _
  | succ k ih =>
    have lifted := repRecords l t k
    simp only [e,e',image,List.map_append,List.map_singleton] at lifted
    have high : Above (replica R t j) (replica R t j (k,0)) (image k a ++ [(k,t)]) := by
      rw [List.cons_append] at e
      simpa only [image,List.map_append,List.map_singleton] using repAbove l e t k
    apply endSwap (repNext l nz k)
    rw [prior,prior,List.append_assoc,List.append_assoc]
    simp only [image,List.map_cons,List.cons_append] at lifted ⊢
    exact attach ih lifted high

theorem repeatedActive {R : Rows} {j t x} (l : Live R j t) (nz : t ≠ 0)
    {q q'} (e : path R j t = q ++ [t]) (e' : path R (j+1) t = q' ++ [t])
    (a : Live R j x) (k) :
    records (replica R t j) (repeated k q (path R j x)) =
      repeated k q' (path R (j+1) x) := by
  obtain ⟨p,u,_⟩ := livePath a
  have b := repRecords a t k
  rw [u] at b
  rw [repeated,repeated,u]
  exact attach (priorEnd l nz e e' k) b (repAbove a u t k)

#print axioms repeatedActive

theorem eliminate {f : X → Nat} (pre tail : List X) {r z : X} (out : r ∉ tail)
    (v : z ∈ tail) (low : f z ≤ f r) : r ∉ records f (pre ++ tail) := by
  induction pre with
  | nil => exact fun h => out (mem_of_records h)
  | cons x p ih =>
    rw [List.cons_append,records]
    split
    · rename_i yes
      intro e
      rcases List.mem_cons.mp e with rfl|e
      · exact Nat.not_le_of_lt (yes _ (List.mem_append_right p v)) low
      exact ih e
    exact ih

theorem repeatedInactive {R : Rows} {j t x} {q} {a : List Nat}
    (e : path R j x = 0::a) (l : ¬ Live R j x) (k) :
    (0,0) ∉ records (replica R t j) (repeated k q (path R j x)) := by
  obtain ⟨z,m,h,n⟩ := hasExit l e
  have w := ordered R j x
  rw [e,List.pairwise_cons] at w
  have bad : (0,0) ∉ image k a := by
    intro p
    obtain ⟨v,mv,eq⟩ := List.mem_map.mp p
    have eq0 : v = 0 := congrArg Prod.snd eq
    exact Nat.ne_of_gt (w.1 v mv) eq0
  rw [repeated,e,image,List.map_cons,← List.singleton_append,← List.append_assoc]
  apply eliminate _ _ bad (List.mem_map.mpr ⟨z,m,rfl⟩)
  simpa [replica,n] using h

/-- The physical paths of all k full blocks before column x in
copy k. Row h itself never needs to be shifted. -/
def extended (R : Rows) (t k x : Nat) : Nat → List Position
  | 0 => repeated k (List.range t) (List.range (x+1))
  | j+1 => records (replica R t j) (extended R t k x j)

def Earlier (R : Rows) (t h : Nat) := ∀ j, j < h → Live R j t

theorem activeTrace {R : Rows} {t h} (nz : t ≠ 0) (source : Earlier R t h)
    (k x : Nat) {j} (le : j ≤ h) (alive : 0 ∈ path R j x)
    {q} (e : path R j t = q ++ [t]) :
    extended R t k x j = repeated k q (path R j x) := by
  induction j generalizing q with
  | zero =>
    have eq : List.range t = q :=
      List.append_cancel_right (List.range_succ.symm.trans e)
    rw [← eq]; rfl
  | succ j ih =>
    obtain ⟨a,f⟩ := last R j t
    rw [extended,ih (by omega) (mem_of_records alive) f]
    exact repeatedActive (source j le) nz f e alive _

theorem activeOrigin {R : Rows} {t h} (nz : t ≠ 0) (source : Earlier R t h)
    (k x : Nat) {j} (le : j ≤ h) :
    (0,0) ∈ extended R t k x j ↔ 0 ∈ path R j x := by
  constructor
  · induction j with
    | zero => exact fun _ => List.mem_range.mpr (Nat.zero_lt_succ _)
    | succ j ih =>
      intro m
      have m0 := ih (by omega) (mem_of_records m)
      obtain ⟨q,e⟩ := last R j t
      obtain ⟨a,u⟩ := startZero m0
      apply Classical.byContradiction
      intro n
      rw [extended,activeTrace nz source k x (by omega) m0 e] at m
      exact repeatedInactive u n k m
  intro m
  obtain ⟨q,e⟩ := last R j t
  rw [activeTrace nz source k x le m e,repeated]
  by_cases key : k = 0
  · subst k
    exact List.mem_append_right _ (List.mem_map.mpr ⟨0,m,rfl⟩)
  have t0 : 0 ∈ path R j t := by
    cases j with
    | zero => exact List.mem_range.mpr (Nat.zero_lt_succ _)
    | succ j => exact source j le
  rw [e] at t0
  have q0 := (List.mem_append.mp t0).resolve_right (by simp [Ne.symm nz])
  apply List.mem_append_left
  clear m e t0
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [prior]
    by_cases z : k = 0
    · subst k
      exact List.mem_append_right _ (List.mem_map.mpr ⟨0,q0,rfl⟩)
    exact List.mem_append_left _ (ih z)

#print axioms activeOrigin

/-- Linear index of a copied column, with block width t. -/
def flat (t : Nat) (v : Position) := v.1 * t + v.2

def loc (t i : Nat) : Position := (i / t, i % t)

theorem locFlat {t : Nat} (v : Position) (small : v.2 < t) :
    loc t (flat t v) = v := by
  obtain ⟨k,x⟩ := v
  change x < t at small
  unfold loc flat
  simp only [Nat.mul_comm k t,Nat.add_comm (t*k) x,Nat.add_mul_div_left _ _ (by omega : 0 < t),
    Nat.div_eq_of_lt small,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

theorem flatLoc (t i : Nat) : flat t (loc t i) = i := Nat.div_add_mod' i t

theorem locAdd {t} (nz : t ≠ 0) (i) :
    loc t (t+i) = ((loc t i).1+1,(loc t i).2) := by
  have e : i % t < t := Nat.mod_lt _ (Nat.pos_of_ne_zero nz)
  have s := locFlat (t:=t) ((loc t i).1+1,(loc t i).2) e
  suffices flat t ((loc t i).1+1,(loc t i).2) = t+i by rw [this] at s; exact s
  unfold flat
  simp only [Nat.succ_mul]
  have q := flatLoc t i
  unfold flat at q
  omega

theorem mapImage (t k n : Nat) :
    (image k (List.range n)).map (flat t) = (List.range n).map (fun x => k*t + x) := by
  simp [image,Function.comp_def,flat]

theorem mapPrior (t k : Nat) :
    (prior (List.range t) k).map (flat t) = List.range (k*t) := by
  induction k with
  | zero => simp [prior]
  | succ k ih =>
    rw [prior,List.map_append,ih,mapImage,Nat.succ_mul,← List.range_add]

def stream (R : Rows) (t : Nat) : Rows := fun j i => replica R t j (loc t i)

theorem smallPos {k t x j} {R : Rows}
    (short : x < t) {w} (m : w ∈ extended R t k x j) : w.2 < t := by
  induction j with
  | succ j ih => exact ih (mem_of_records m)
  | zero =>
    rw [extended,repeated] at m
    rcases List.mem_append.mp m with m|m
    · rename_i original
      clear short original
      induction k with
      | zero => contradiction
      | succ k ih =>
        rcases List.mem_append.mp m with m|m
        · exact ih m
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
        exact List.mem_range.mp mz
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    have l := List.mem_range.mp mz
    exact Nat.lt_of_le_of_lt (Nat.le_of_lt_succ l) short

theorem mapExtended {t k x} (R : Rows) (short : x < t) (j : Nat) :
    path (stream R t) j (k*t+x) = (extended R t k x j).map (flat t) := by
  induction j with
  | zero =>
    rw [path,extended,repeated,List.map_append,mapPrior,mapImage,Nat.add_assoc,← List.range_add]
  | succ j ih =>
    rw [path,extended,ih,← mapRecords]
    apply congrArg (List.map _)
    apply recordsOn
    intro a ma b mb
    simp only [stream,locFlat a (smallPos short ma),locFlat b (smallPos short mb)]

#print axioms mapExtended

theorem liveStream {R : Rows} {t h} (nz : t ≠ 0) (source : Earlier R t h)
    (i : Nat) {j} (lt : j < h) :
    Live (stream R t) j i ↔ Live R j (i%t) := by
  have rem := Nat.mod_lt i (Nat.pos_of_ne_zero nz)
  have e := mapExtended (k:=i/t) R rem (j+1)
  rw [show i/t*t + i%t = i from flatLoc t i] at e
  unfold Live
  rw [e,List.mem_map]
  constructor
  · rintro ⟨v,m,g⟩
    have h0 := locFlat v (smallPos rem m)
    rw [g] at h0
    have z : v = (0,0) := by simpa [loc] using h0.symm
    rw [z] at m
    exact (activeOrigin nz source _ _ lt).mp m
  intro l
  exact ⟨(0,0),(activeOrigin nz source _ _ lt).mpr l,by simp [flat]⟩

theorem pathLimit {R : Rows} {j i v} (m : v ∈ path R j i) : v ≤ i := by
  induction j with
  | zero => exact Nat.le_of_lt_succ (List.mem_range.mp m)
  | succ j ih => exact ih (mem_of_records m)

theorem pathEq {R S : Rows} {j i}
    (e : ∀ a, a < j → ∀ b, b ≤ i → R a b = S a b) :
    path R j i = path S j i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [path,path,← ih (fun a l => e a (by omega))]
    apply recordsOn
    intro x mx y my
    rw [e j (by omega) _ (pathLimit mx),e j (by omega) _ (pathLimit my)]

def word (R : Rows) (t h : Nat) : Rows :=
  fun j i => if j < h then stream R t j i else R j (i%t)

theorem liveWord {R : Rows} {t h} (nz : t ≠ 0) (source : Earlier R t h)
    (i : Nat) {j} (lt : j < h) :
    Live (word R t h) j i ↔ Live R j (i%t) := by
  have e : path (word R t h) (j+1) i = path (stream R t) (j+1) i := by
    apply pathEq
    intro a l b _
    simp [word,show a < h by omega]
  unfold Live
  rw [e]
  exact liveStream nz source i lt

def rebase (R : Rows) (t h : Nat) (M : Rows) : Rows :=
  fun j i => M j i + if j < h ∧ Live M j i then delta R t j else 0

theorem wordStart {R : Rows} {t h i} (p : i < t) (j) :
    word R t h j i = R j i := by
  simp [word,stream,loc,replica,Nat.mod_eq_of_lt p,Nat.div_eq_of_lt p]

theorem wordStep {R : Rows} {t h} (nz : t ≠ 0) (source : Earlier R t h)
    (j i : Nat) :
    word R t h j (t+i) = rebase R t h (word R t h) j i := by
  unfold rebase
  by_cases low : j < h
  · have eq := liveWord nz source i low
    simp only [low,true_and,eq,word,if_true,stream,locAdd nz,replica]
    by_cases live : Live R j (i%t)
    · simp [loc,live,Nat.succ_mul,Nat.add_assoc]
    simp [loc,live]
  simp [word,low,Nat.add_mod_left]

#print axioms liveWord
#print axioms wordStep

def SameUntil (R S : Rows) (n : Nat) := ∀ i, i < n → ∀ j, R j i = S j i

theorem rebaseLocal {R S T : Rows} {i t h}
    (pre : ∀ v, v ≤ i → ∀ a, S a v = T a v) (j) :
    rebase R t h S j i = rebase R t h T j i := by
  have sup : Live S j i ↔ Live T j i := by
    unfold Live
    rw [pathEq (R:=S) (S:=T) (fun a _ b l => pre b l a)]
  simp only [rebase,sup,pre _ (Nat.le_refl _)]

def drop (R : Rows) (t : Nat) : Rows := fun j i => R j (t+i)

/-- A strictly earlier column supplies every copied value. No
monotonicity assumption about an iterated graft is used. -/
theorem throughDiff {R : Rows} {t h n} (nz : t ≠ 0) (source : Earlier R t h)
    (same : SameUntil (rebase R t h R) (drop R t) n) :
    ∀ i, i ≤ n → ∀ j, word R t h j (t+i) = rebase R t h R j i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro le j
    rw [wordStep nz source]
    apply rebaseLocal
    intro v hv a
    by_cases low : v < t
    · exact wordStart low a
    let d := v-t
    have eq : v = t+d := by unfold d; omega
    have lt : d < i := by omega
    rw [eq,ih d lt (by omega),same d (by omega)]
    rfl

def First (M N : Rows) (i j : Nat) :=
  SameUntil M N i ∧ (∀ a, a < j → M a i = N a i) ∧ M j i < N j i

theorem negative {R : Rows} {t h i j} (nz : t ≠ 0) (source : Earlier R t h)
    (diff : First (rebase R t h R) (drop R t) i j) :
    First (drop (word R t h) t) (drop R t) i j := by
  have eq := throughDiff nz source diff.1
  exact ⟨fun v m a => (eq v (Nat.le_of_lt m) a).trans (diff.1 v m a),
    fun a m => (eq i (Nat.le_refl _) a).trans (diff.2.1 a m),
    by unfold drop; rw [eq i (Nat.le_refl _)]; exact diff.2.2⟩

theorem positive {R : Rows} {t h i j} (nz : t ≠ 0) (source : Earlier R t h)
    (diff : First (drop R t) (rebase R t h R) i j) :
    First (drop R t) (drop (word R t h) t) i j := by
  have eq := throughDiff nz source (n:=i) (fun a l b => (diff.1 a l b).symm)
  exact ⟨fun v m a => (diff.1 v m a).trans (eq v (Nat.le_of_lt m) a).symm,
    fun a m => (diff.2.1 a m).trans (eq i (Nat.le_refl _) a).symm,
    by unfold drop; rw [eq i (Nat.le_refl _)]; exact diff.2.2⟩

#print axioms throughDiff
#print axioms negative
#print axioms positive

theorem depthInCopy {R : Rows} {t h} (nz : t ≠ 0) (source : Earlier R t h) (ph : 0 < h)
    {i} (pos : 0 < i) :
    R 0 t < word R t h 0 (t+i) := by
  have live := source 0 ph
  have lt := activeAbove live nz
  have m := Nat.mod_lt i (Nat.pos_of_ne_zero nz)
  have v := activeBefore live (v:=i%t) (List.mem_range.mpr (by omega))
  have e := repActive t ((loc t i).1+1) v
  simp only [word,ph,if_true,stream,locAdd nz]
  change R 0 t < replica R t 0 ((loc t i).1+1,i%t)
  rw [e,Nat.succ_mul]
  by_cases small : i < t
  · have nz' : i%t ≠ 0 := by rw [Nat.mod_eq_of_lt small]; omega
    have b := activeAbove v nz'
    unfold delta
    omega
  have a := Nat.div_pos (Nat.le_of_not_gt small) (Nat.pos_of_ne_zero nz)
  have b : 0 < (loc t i).1 * delta R t 0 := Nat.mul_pos a (Nat.sub_pos_of_lt lt)
  have c : R 0 0 ≤ R 0 (i%t) := by
    by_cases z : i%t = 0
    · rw [z]; exact Nat.le_refl _
    exact Nat.le_of_lt (activeAbove v z)
  unfold delta at *
  omega

theorem matchedTarget {R : Rows} {t h n} (nz : t ≠ 0) (source : Earlier R t h)
    (same : SameUntil (rebase R t h R) (drop R t) n) :
    SameUntil (drop (word R t h) t) (drop R t) n :=
  fun i l j => (throughDiff nz source same i (Nat.le_of_lt l) j).trans (same i l j)

theorem endPositive {R : Rows} {t h n} (nz : t ≠ 0) (source : Earlier R t h)
    (ph : 0 < h) (n0 : 0 < n) (exit : R 0 (t+n) ≤ R 0 t)
    (same : SameUntil (rebase R t h R) (drop R t) n) :
    First (drop R t) (drop (word R t h) t) n 0 :=
  ⟨fun a l j => (matchedTarget nz source same a l j).symm,
    fun _ l => False.elim (Nat.not_lt_zero _ l),
    Nat.lt_of_le_of_lt exit (depthInCopy nz source ph n0)⟩

#print axioms endPositive

end IHMS2.Copies
