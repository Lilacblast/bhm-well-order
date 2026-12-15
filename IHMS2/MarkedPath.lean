import IHMS2.ObservedRange

/- Relative words on a marked array. The key is used only for path
selection. Output letters retain both tag rank and data. -/
namespace IHMS2.Marked
open Copies Spine Field Letter

abbrev Sheet := Nat → Nat → Letter

def key : Letter → Nat
  | num n => n+1
  | _ => 0

def level : Letter → Nat
  | num n => n
  | _ => 0

def keys (T : Sheet) : Rows := fun j i => key (T j i)

def plain (T : Sheet) := ∀ j i, Field.raw (T j i)

def regular (T : Sheet) (k x : Nat) := ∀ j, j < k → 0 < keys T j x

def gate (R : Rows) (j x z : Nat) :=
  x ∈ path R j z ∧ ∀ v ∈ path R j z, x < v → v < z → R j x < R j v

open Classical in
noncomputable def code (T : Sheet) (k x : Nat) : Codes := fun j i =>
  if j < k then
    if i = 0 then num 0
    else if gate (keys T) j x (x+i) then relative (level (T j x)) (T j (x+i))
    else T j (x+i)
  else T j (x+i)

def encode (M : Rows) : Sheet := fun j i => num (M j i)

variable {M R : Rows} {T : Sheet} {x y z r s h i j p k w t : Nat}

theorem encodePath (M : Rows) (j p : Nat) :
    path (keys (encode M)) j p = path M j p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [path,path,ih]
    exact recordsOn (by simp [keys,encode,key])

theorem keepRoot (m : x ∈ path R j z)
    (b : ∀ u ∈ path R j z, x < u → R j x < R j u) :
    x ∈ path R (j+1) z := by
  obtain ⟨q,e⟩ := before m
  have pw := ordered R j z
  rw [e,List.pairwise_append] at pw
  have a : Above (R j) (R j x) q := fun u h =>
    b _ (e.symm ▸ List.mem_append_right _ h) (pw.2.2 _ (memLast _ _ _) _ h)
  rw [path,e,pathEnd R j x,List.append_assoc,List.singleton_append,survive _ _ a]
  have l := memLast R (j+1) x
  rw [path,pathEnd R j x] at l
  exact List.mem_append_left _ l

theorem gateIff {l : x < z} :
    x ∈ path R (j+1) z ↔ gate R j x z ∧ R j x < R j z := by
  constructor
  · intro m
    exact ⟨⟨mem_of_records m,fun _ u t _ => insideRank m u t⟩,
      insideRank m (memLast _ _ _) l⟩
  rintro ⟨⟨m,q⟩,a⟩
  apply keepRoot m
  intro v u f
  rcases Nat.lt_or_eq_of_le (pathLimit u) with t|t
  · exact q v u f t
  subst v;exact a

theorem gateAlong (m : gate R j x z) (p : y ∈ path R j z)
    (lo : x ≤ y) (hi : y < z) : x ∈ path R (j+1) y := by
  apply keepRoot (comparable m.1 p lo)
  intro u q lt
  exact m.2 u (transit q p) lt (Nat.lt_of_le_of_lt (pathLimit q) hi)

theorem dropMem (l : x ≤ z) :
    x ∈ path R j z ↔ 0 ∈ path (drop R x) j (z-x) := by
  cases j with
  | zero => simp [path];omega
  | succ j => exact inDrop l

theorem downMem (x j i t : Nat) :
    x+i ∈ path R j (x+t) ↔ i ∈ path (drop R x) j t := by
  obtain ⟨a,lo,u⟩ := pathDrop R x j t
  have out : x+i ∉ a := fun m => by have := lo _ m;omega
  rw [u,List.mem_append,or_iff_right out]
  simp

theorem gateReady :
    gate R j x (x+t) ↔ ready (drop R x) j t := by
  have lift (v) : x ∈ path R (j+1) (x+v) ↔ Live (drop R x) j v := by
    simpa using (inDrop (Y:=R) (j:=j) (Nat.le_add_right x v))
  have base : x ∈ path R j (x+t) ↔ 0 ∈ path (drop R x) j t := by
    simpa using (dropMem (R:=R) (j:=j) (Nat.le_add_right x t))
  constructor
  · intro g
    exact ⟨base.mp g.1,fun v m l => (lift v).mp (gateAlong g
      ((downMem x j v t).mpr m) (Nat.le_add_right _ _) (by omega))⟩
  intro q
  refine ⟨base.mpr q.1,?_⟩
  intro y m a b
  have e : x + (y-x) = y := by omega
  have u := (downMem (R:=R) x j (y-x) t).mp (by rw [e];exact m)
  have on := (lift (y-x)).mpr (q.2 _ u (by omega))
  rw [e] at on
  exact insideRank on (memLast _ _ _) a

theorem actualCode (M : Rows) (k x : Nat) :
    code (encode M) k x = localCode k (drop M x) := by
  funext j i
  have g : gate (keys (encode M)) j x (x+i) ↔ ready (drop M x) j i := by
    rw [← gateReady];simp only [gate,encodePath,keys,encode,key,Nat.add_lt_add_iff_right]
  unfold code localCode
  by_cases low : j < k
  · by_cases zero : i = 0
    · subst i
      simp [low,g,encode,drop,readyOfLive (liveZero (drop M x) j),fixed,liveZero]
    by_cases go : ready (drop M x) j i
    · have l : Live (drop M x) j i ↔ M j x < M j (x+i) := by
        have e := gateIff (R:=M) (j:=j) (l:=show x < x+i by omega)
        rw [gateReady,and_iff_right go] at e
        simpa using ((inDrop (Y:=M) (j:=j) (Nat.le_add_right x i)).symm.trans e)
      simp [low,g,zero,go,encode,level,relative,fixed,l,drop]
      split <;> split <;> first | rfl | omega
    simp [low,g,zero,go,encode,drop]
  simp [low,encode,drop]

#print axioms actualCode

def lift (x : Nat) (u : List Nat) := u.map (x+·)

theorem liftMem {l : List Nat} (m : i ∈ l) (x : Nat) : x+i ∈ lift x l :=
  List.mem_map.mpr ⟨i,m,rfl⟩

def Local (R : Rows) (j x t : Nat) (l : List Nat) :=
  path R j (x+t) = path R j x ++ lift x l

def Internal (R : Rows) (j x y t : Nat) :=
  ∃ l, Local R j x t l ∧ Local R j y t l

def Outside (R : Rows) (j x y t : Nat) :=
  ∃ pre l, (∀ u ∈ pre, u < x) ∧ (∀ i ∈ l, 0 < i) ∧
    path R j (x+t) = pre ++ lift x l ∧ path R j (y+t) = pre ++ lift y l

variable {l : List Nat}

theorem Local.on (a : Local R j x t l) : x ∈ path R j (x+t) := by
  rw [a]; exact List.mem_append_left _ (memLast _ _ _)

theorem Local.member (a : Local R j x t l) (m : i ∈ l) :
    x+i ∈ path R j (x+t) := by
  rw [a]; exact List.mem_append_right _ (liftMem m _)

theorem Local.info (a : Local R j x t l) (m : i ∈ l) : 0 < i ∧ i ≤ t := by
  have pw := ordered R j (x+t)
  rw [show path R j (x+t) = _ from a,List.pairwise_append] at pw
  have b := pw.2.2 _ (memLast _ _ _) _ (liftMem m x)
  have c := pathLimit (a.member m)
  omega

theorem Local.sorted (a : Local R j x t l) : l.Pairwise (· < ·) := by
  have pw := ordered R j (x+t)
  rw [show path R j (x+t) = _ from a,List.pairwise_append] at pw
  simpa [lift,List.pairwise_map] using pw.2.1

theorem Local.gate (a : Local R j x t l) (m : i ∈ l) :
    Marked.gate R j x (x+i) ↔ ∀ v ∈ l, v < i → R j x < R j (x+v) := by
  have z := a.member m
  have lo := a.on
  constructor
  · intro g v y b
    have pos := (a.info y).1
    exact g.2 _ (comparable (a.member y) z (by omega)) (by omega) (by omega)
  intro e
  refine ⟨comparable lo z (Nat.le_add_right _ _),?_⟩
  intro v u f g
  have b := transit u z
  rw [show path R j (x+t) = _ from a,List.mem_append] at b
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp (b.resolve_left (fun m => Nat.not_le_of_lt f (pathLimit m)))
  exact e w h (by omega)

theorem heldMatch {a b c d : Letter} (la : 0 < key a) (lb : 0 < key b)
    (rc : Field.raw c) (rd : Field.raw d)
    (eq : relative (level a) c = relative (level b) d) :
    (key a < key c ∧ key b < key d ∧ key c - key a = key d - key b) ∨
    (key c ≤ key a ∧ key d ≤ key b ∧ c = d) := by
  cases a <;> cases b <;> simp [key] at la lb
  cases c <;> cases d <;> simp [key,level,Field.raw,relative] at *
  all_goals (repeat' split at eq) <;> simp_all <;> omega

#print axioms Local.gate
#print axioms heldMatch

def climb (R : Rows) (j x : Nat) (l : List Nat) :=
  records (fun i => R j (x+i)) l

def Aloft (R : Rows) (j x : Nat) (l : List Nat) :=
  ∀ v ∈ l, R j x < R j (x+v)

theorem Local.climb (a : Local R j x t l) (hi : Aloft R j x l) :
    Local R (j+1) x t (Marked.climb R j x l) := by
  have h : Above (R j) (R j x) (lift x l) := by
    intro y m
    obtain ⟨v,q,rfl⟩ := List.mem_map.mp m
    exact hi v q
  unfold Local at *
  rw [path,a,pathEnd R j x,List.append_assoc,List.singleton_append,survive _ _ h,
    path,pathEnd R j x]
  exact congrArg (_ ++ ·) (mapRecords l (x+·) (R j)).symm

def Levels (R : Rows) (j x y : Nat) (l : List Nat) :=
  ∀ i ∈ l, R j (x+i) = R j (y+i)

theorem trimTogether (f : Nat → Nat) (pre : List Nat)
    (e : ∀ i ∈ l, f (x+i) = f (y+i)) :
    ∃ a b, a.Sublist pre ∧ b.Sublist l ∧
      records f (pre ++ lift x l) = a ++ lift x b ∧
      records f (pre ++ lift y l) = a ++ lift y b := by
  induction pre with
  | nil =>
    have q : records (fun i => f (x+i)) l = records (fun i => f (y+i)) l := by
      apply recordsOn
      intro i m j n;rw [e i m,e j n]
    refine ⟨[],_,.slnil,recordsSub (f:=fun i => f (x+i)) (p:=l),?_,?_⟩
    · exact (mapRecords l (x+·) f).symm
    rw [q]
    exact (mapRecords l (y+·) f).symm
  | cons z pre ih =>
    obtain ⟨a,b,sa,sb,m,n⟩ := ih
    have u : Above f (f z) (pre ++ lift x l) ↔ Above f (f z) (pre ++ lift y l) := by
      rw [above_append,above_append]
      simp only [Above,lift,List.mem_map]
      constructor
      · rintro ⟨d,q⟩
        refine ⟨d,?_⟩
        rintro _ ⟨i,p,rfl⟩;rw [← e i p];exact q _ ⟨i,p,rfl⟩
      rintro ⟨d,q⟩
      refine ⟨d,?_⟩
      rintro _ ⟨i,p,rfl⟩;rw [e i p];exact q _ ⟨i,p,rfl⟩
    rw [List.cons_append,List.cons_append,records,records]
    by_cases d : Above f (f z) (pre ++ lift x l)
    · exact ⟨z::a,b,.cons₂ _ sa,sb,by rw [if_pos d,m];rfl,by rw [if_pos (u.mp d),n];rfl⟩
    exact ⟨a,b,.cons _ sa,sb,by rw [if_neg d,m],by rw [if_neg (mt u.mpr d),n]⟩

theorem Outside.step {pre : List Nat}
    (a : ∀ u ∈ pre, u < x) (b : ∀ i ∈ l, 0 < i)
    (m : records (R j) (path R j (x+t)) = records (R j) (pre ++ lift x l))
    (n : records (R j) (path R j (y+t)) = records (R j) (pre ++ lift y l))
    (e : Levels R j x y l) : Outside R (j+1) x y t := by
  obtain ⟨u,v,f,g,p,q⟩ := trimTogether (R j) pre e
  exact ⟨u,v,fun _ h => a _ (f.subset h),fun _ h => b _ (g.subset h),m.trans p,n.trans q⟩

#print axioms Outside.step

end IHMS2.Marked
