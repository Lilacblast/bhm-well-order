import IHMS2.ExternalCap

namespace IHMS2.Copies
open Spine Columns

variable {Y M : Rows} {x y z r s h i j p : Nat}

theorem suffixSub {T : Type} (f : T → Nat) (p q : List T) :
    ∃ t, t.Sublist p ∧ records f (p ++ q) = t ++ records f q := by
  induction p with
  | nil => exact ⟨[],.slnil,rfl⟩
  | cons v p ih =>
    obtain ⟨t,m,e⟩ := ih
    rw [List.cons_append,records,e]
    split
    · exact ⟨v::t,.cons₂ _ m,rfl⟩
    exact ⟨t,.cons _ m,rfl⟩

theorem pathDrop (Y : Rows) (r j x : Nat) :
    ∃ pre : List Nat, (∀ y ∈ pre, y < r) ∧
      path Y j (r+x) = pre ++ (path (drop Y r) j x).map (r + ·) := by
  induction j with
  | zero =>
    refine ⟨List.range r,fun y m => List.mem_range.mp m,?_⟩
    simp only [path, Nat.add_assoc, List.range_add]
  | succ j ih =>
    obtain ⟨t,a,b⟩ := ih
    obtain ⟨u,incl,e⟩ := suffixSub (Y j) t ((path (drop Y r) j x).map (r + ·))
    refine ⟨u,?_,?_⟩
    · exact fun _ m => a _ (incl.subset m)
    · rw [path,b,e,path]
      exact congrArg (u ++ ·) (mapRecords _ _ (Y j)).symm

theorem inDrop (l : r ≤ x) :
    r ∈ path Y (j+1) x ↔ Live (drop Y r) j (x-r) := by
  obtain ⟨t,a,e⟩ := pathDrop Y r (j+1) (x-r)
  rw [Nat.add_sub_of_le l] at e
  have no : r ∉ t := fun m => Nat.lt_irrefl _ (a _ m)
  rw [e,List.mem_append,or_iff_right no]
  simp [Live]

theorem priorRows (m : r ∈ path Y h x) (l : j ≤ h) : r ∈ path Y j x := by
  induction h with
  | zero => simp only [Nat.le_zero.mp l]; exact m
  | succ h ih =>
    rcases Nat.lt_or_eq_of_le l with a|a
    · exact ih (mem_of_records m) (Nat.le_of_lt_succ a)
    rw [a]; exact m

theorem candidateOfPath (m : r ∈ path Y h p) (l : r < p) : Candidate Y h p r :=
  ⟨l,fun _ u => (inDrop (Nat.le_of_lt l)).mp (priorRows m u)⟩

theorem comparable (m : r ∈ path Y h x) (n : s ∈ path Y h x) (l : r ≤ s) :
    r ∈ path Y h s := by
  obtain ⟨t,e⟩ := before n
  have pw := ordered Y h x
  rw [e,List.pairwise_append] at pw
  rw [e,List.mem_append] at m
  exact m.resolve_right (fun a => Nat.not_lt_of_le l (pw.2.2 _ (memLast _ _ _) _ a))

theorem transit (m : r ∈ path Y h s) (n : s ∈ path Y h x) : r ∈ path Y h x := by
  obtain ⟨_,e⟩ := before n
  rw [e]; exact List.mem_append_left _ m

#print axioms pathDrop

def dad (Y : Rows) (h p : Nat) := (path Y (h+1) p).dropLast.getLast?

def Canonical (Y : Rows) (h p : Nat) :=
  ∀ x, x ≤ p → Y h x = (dad Y h x).elim 0 (fun r => Y h r + 1)

theorem dadPath (e : dad Y h p = some s) : s ∈ path Y (h+1) p ∧ s < p := by
  obtain ⟨t,a⟩ := last Y (h+1) p
  rw [dad,a,List.dropLast_concat] at e
  have m := List.mem_of_getLast? e
  have pw := ordered Y (h+1) p
  rw [a,List.pairwise_append] at pw
  rw [a]
  exact ⟨List.mem_append_left _ m,pw.2.2 _ m _ List.mem_cons_self⟩

theorem insideRank (m : r ∈ path Y (h+1) p) (n : s ∈ path Y h p)
    (l : r < s) : Y h r < Y h s := by
  have v : r ∈ path Y h p := mem_of_records m
  obtain ⟨a,e⟩ := before v
  obtain ⟨t,b⟩ := last Y h r
  rw [b,List.append_assoc,List.singleton_append] at e
  have pw := ordered Y h p
  rw [e,List.pairwise_append,List.pairwise_cons] at pw
  have fst : r ∉ t := fun g => Nat.lt_irrefl _ (pw.2.2 _ g _ List.mem_cons_self)
  have snd : r ∉ a := fun g => Nat.lt_irrefl _ (pw.2.1.1 _ g)
  rw [path,e] at m
  apply retainedBefore _ t a _ fst snd m
  rw [e,List.mem_append,List.mem_cons] at n
  exact (n.resolve_left (fun g =>
    Nat.lt_asymm l (pw.2.2 _ g _ List.mem_cons_self))).resolve_left (Nat.ne_of_gt l)

def Tmp (Y : Rows) (h p s r : Nat) :=
  dad Y h r = dad Y h s ∧ r ∈ path Y h p

def TailEq (Y : Rows) (h r s : Nat) := ∀ j, h < j → Y j r = Y j s

def InR (Y : Rows) (h p s r : Nat) := Tmp Y h p s r ∧ TailEq Y h r s

theorem Tmp.height (u : Tmp Y h p s r) (can : Canonical Y h p)
    (e : dad Y h p = some s) : Y h r = Y h s := by
  rw [can r (pathLimit u.2),can s (Nat.le_of_lt (dadPath e).2),u.1]

theorem Tmp.bound (u : Tmp Y h p s r) (can : Canonical Y h p)
    (e : dad Y h p = some s) : r ≤ s := by
  exact Nat.le_of_not_lt (fun g => Nat.ne_of_lt
    (insideRank (dadPath e).1 u.2 g) (u.height can e).symm)

theorem Tmp.candidate (u : Tmp Y h p s r) (can : Canonical Y h p)
    (e : dad Y h p = some s) : Candidate Y h p r :=
  candidateOfPath u.2 (Nat.lt_of_le_of_lt (u.bound can e) (dadPath e).2)

theorem ordinaryRoot (e : dad Y h p = some s) : InR Y h p s s :=
  ⟨⟨rfl,mem_of_records (dadPath e).1⟩,fun _ _ => rfl⟩

#print axioms Tmp.candidate

open Classical in
noncomputable def physical (Y : Rows) (h p s : Nat) :=
  ((((List.range (p+1)).filter fun r => decide (Tmp Y h p s r)).reverse).filter
    fun r => decide (TailEq Y h r s))

theorem physicalMem : r ∈ physical Y h p s ↔ InR Y h p s r := by
  simp only [physical,List.mem_filter,List.mem_reverse,List.mem_range,decide_eq_true_eq]
  exact ⟨fun m => ⟨m.1.2,m.2⟩,fun m =>
    ⟨⟨Nat.lt_succ_of_le (pathLimit m.1.2),m.1⟩,m.2⟩⟩

theorem physicalOrdered (Y : Rows) (h p s : Nat) :
    (physical Y h p s).Pairwise (· > ·) := by
  unfold physical
  apply List.Pairwise.sublist List.filter_sublist
  rw [List.pairwise_reverse]
  exact List.Pairwise.sublist List.filter_sublist List.pairwise_lt_range

theorem physicalFirst (can : Canonical Y h p) (e : dad Y h p = some s) :
    ∃ xs, physical Y h p s = s::xs := by
  have m := physicalMem.mpr (ordinaryRoot e)
  have pw := physicalOrdered Y h p s
  cases u : physical Y h p s with
  | nil => rw [u] at m; contradiction
  | cons x xs =>
    have q : x ∈ physical Y h p s := u.symm ▸ List.mem_cons_self
    have l := (physicalMem.mp q).1.bound can e
    rw [u] at pw m
    rcases List.mem_cons.mp m with g|t
    · exact ⟨xs,by rw [g]⟩
    exact False.elim (Nat.not_lt_of_le l ((List.pairwise_cons.mp pw).1 _ t))

def Extrinsic (Y : Rows) (h p s r j x : Nat) :=
  ∃ z, Tmp Y h p s z ∧ r ≤ z ∧ z ∈ path Y (j+1) x

theorem active (m : Tmp Y h p s r) (l : j < h) (x : Nat) :
    Extrinsic Y h p s r j (r+x) ↔ Live (drop Y r) j x := by
  have a : r ∈ path Y (j+1) (r+x) ↔ Live (drop Y r) j x := by
    simpa using (inDrop (Y:=Y) (j:=j) (Nat.le_add_right r x))
  rw [← a]
  exact ⟨fun ⟨_,k,q,t⟩ => transit (priorRows (comparable m.2 k.2 q) l) t,
    fun t => ⟨r,m,Nat.le_refl _,t⟩⟩

theorem zeroDelta (can : Canonical Y h p) (e : dad Y h p = some s)
    (m : Tmp Y h p s r) : Y h p = Y h r+1 := by
  rw [m.height can e,can p (Nat.le_refl p),e]; rfl

theorem depthDistinct (ph : 0 < h) (m : Tmp Y h p s r) (a : Tmp Y h p s x)
    (l : r < x) : Y 0 r < Y 0 x :=
  insideRank (priorRows m.2 ph) (priorRows a.2 (Nat.zero_le _)) l

#print axioms physicalFirst
#print axioms active

def programDelta (Y : Rows) (h p r j : Nat) :=
  if j < h then Y j p - Y j r else if j = h then Y j p - Y j r - 1 else 0

open Classical in
noncomputable def getBx (Y : Rows) (h p s r k : Nat) : Rows := fun j i =>
  Y j (r+i) + if Extrinsic Y h p s r j (r+i) then k * programDelta Y h p r j else 0

theorem actualColumn (can : Canonical Y h p) (e : dad Y h p = some s)
    (m : Tmp Y h p s r) (k j i : Nat) :
    getBx Y h p s r k j i = drop Y r j i +
      if j < h ∧ Live (drop Y r) j i then k * delta (drop Y r) (p-r) j else 0 := by
  have rle := Nat.le_of_lt (m.candidate can e).1
  by_cases l : j < h
  · unfold getBx
    rw [active m l]
    simp [programDelta,l,delta,drop,Nat.add_sub_of_le rle]
  have d : programDelta Y h p r j = 0 := by
    unfold programDelta
    rw [if_neg l]; split
    · subst j; rw [zeroDelta can e m]; omega
    rfl
  simp [getBx,l,d,drop]

theorem actualTrial (can : Canonical Y h p) (e : dad Y h p = some s)
    (m : Tmp Y h p s r) :
    cols Y 0 p ++ cols (getBx Y h p s r 1) 0 (p-r+1) = trial Y h p r := by
  have eq : getBx Y h p s r 1 = rebase (drop Y r) (p-r) h (drop Y r) := by
    funext j i
    rw [actualColumn can e m]
    simp [rebase]
  rw [eq]; rfl

theorem actualWord (can : Canonical Y h p) (e : dad Y h p = some s)
    (m : Tmp Y h p s r) (orig : Unchanged Y M h p)
    (k j : Nat) (li : i < p-r) :
    getBx Y h p s r k j i = word (drop M r) (p-r) h j (k*(p-r)+i) := by
  have l := (m.candidate can e).1
  have sh := oldPrefix orig.pre r
  have same : drop Y r j i = drop M r j i := sh _ li _
  have a : loc (p-r) (k*(p-r)+i) = (k,i) := locFlat (v:=(k,i)) li
  have b : (k*(p-r)+i)%(p-r) = i := congrArg Prod.snd a
  rw [actualColumn can e m,same]
  by_cases low : j < h
  · have sup : Live (drop Y r) j i ↔ Live (drop M r) j i := by
      unfold Live
      rw [pathEq (R:=drop Y r) (S:=drop M r)
        (fun u _ v d => sh v (Nat.lt_of_le_of_lt d li) u)]
    have d : delta (drop Y r) (p-r) j = delta (drop M r) (p-r) j := by
      simp only [delta,drop,Nat.add_sub_of_le (Nat.le_of_lt l),Nat.add_zero,
        orig.below _ low,orig.pre _ l]
    simp [word,low,stream,a,replica,sup,d]
  simp [word,low,b]

#print axioms actualTrial
#print axioms actualWord

structure Lengths (M : Rows) (w : Nat) (b : Nat → Nat) : Prop where
  bound : ∀ x, x < w → 0 < b x ∧ x + b x ≤ w
  inside : ∀ x, x < w → ∀ y, x < y → y < x + b x → M 0 x < M 0 y
  outside : ∀ x, x < w → x + b x < w → M 0 (x+b x) ≤ M 0 x

variable {w : Nat} {b : Nat → Nat}

theorem Lengths.sub (sizes : Lengths M w b) (pw : p < w) :
    SubtreeSize M p (w-p) (b p) :=
  ⟨(sizes.bound p pw).1,Nat.le_sub_of_add_le' (sizes.bound p pw).2,
    fun g => sizes.outside p pw (by omega)⟩

theorem Lengths.nested (sizes : Lengths M w b) (pw : p < w) (ph : 0 < h)
    (u : Candidate M h p r) : p-r + b p ≤ b r := by
  obtain ⟨l,incl⟩ := u
  have rw : r < w := Nat.lt_trans l pw
  have root := (inDrop (Nat.le_of_lt l)).mpr (incl 0 ph)
  have reach : ∀ x, r < x → x ≤ p → M 0 r < M 0 x :=
    fun x a c => insideRank root (List.mem_range.mpr (Nat.lt_succ_of_le c)) a
  obtain ⟨pos,_⟩ := sizes.bound r rw
  obtain ⟨_,fit⟩ := sizes.bound p pw
  apply Classical.byContradiction
  intro q
  have f := sizes.outside r rw (by omega)
  rcases Nat.lt_or_ge p (r+b r) with a|a
  · exact Nat.not_lt_of_le f (Nat.lt_trans (reach _ l (Nat.le_refl _))
      (sizes.inside _ pw _ a (by omega)))
  exact Nat.not_lt_of_le f (reach _ (by omega) a)

def IsPicked (Y : Rows) (h p r : Nat) :=
  ∃ s xs, dad Y h p = some s ∧ physical Y h p s = s::xs ∧ selected Y h p s xs = r

theorem pickExists (can : Canonical Y h p) (pos : 0 < Y h p) :
    ∃ r, IsPicked Y h p r := by
  have a := can p (Nat.le_refl p)
  cases d : dad Y h p with
  | none => simp [d] at a; omega
  | some s =>
    obtain ⟨xs,e⟩ := physicalFirst can d
    exact ⟨_,s,xs,d,e,rfl⟩

theorem pickIn (e : dad Y h p = some s)
    (pick : IsPicked Y h p r) : InR Y h p s r := by
  obtain ⟨a,xs,v,b',rfl⟩ := pick
  have q : a = s := Option.some.inj (v.symm.trans e)
  subst a
  have ord := physicalOrdered Y h p s
  rw [b'] at ord
  apply physicalMem.mp
  rw [b']
  exact (selectedSpec ord).1

#print axioms Lengths.nested
#print axioms pickExists

noncomputable def blockStream (Y : Rows) (h p s r : Nat) : Rows :=
  fun j i => getBx Y h p s r (i/(p-r)+1) j (i%(p-r))

noncomputable def output (Y : Rows) (h p s r k : Nat) :=
  cols Y 0 p ++ cols (blockStream Y h p s r) 0 (k*(p-r))

theorem blockMatch (can : Canonical Y h p) (e : dad Y h p = some s)
    (m : Tmp Y h p s r) (orig : Unchanged Y M h p) :
    blockStream Y h p s r = drop (word (drop M r) (p-r) h) (p-r) := by
  funext j i
  have pos := Nat.sub_pos_of_lt (m.candidate can e).1
  have a := actualWord can e m orig (i/(p-r)+1) j (Nat.mod_lt i pos)
  have l : (i/(p-r)+1)*(p-r)+i%(p-r) = p-r+i := by
    rw [Nat.add_mul,Nat.one_mul]
    have := Nat.div_add_mod' i (p-r)
    omega
  rw [l] at a
  exact a

theorem programMatch (can : Canonical Y h p) (e : dad Y h p = some s)
    (m : Tmp Y h p s r) (orig : Unchanged Y M h p) (k : Nat) :
    output Y h p s r k = expanded (cols M 0 p) (drop M r) (p-r) h k := by
  unfold output
  rw [blockMatch can e m orig,equalLen orig.pre]
  rfl

theorem targetMatch (l : r < p) (fit : p ≤ w) :
    target (cols M 0 p) (drop M r) (p-r) (w-p) = cols M 0 w := by
  have d : drop (drop M r) (p-r) = drop M p := by
    funext j i; simp only [drop,← Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt l)]
  unfold target
  rw [d]
  have a : List.range w = List.range p ++ (List.range (w-p)).map (p + ·) := by
    rw [← List.range_add,Nat.add_sub_of_le fit]
  unfold cols
  rw [a,List.map_append,List.map_map]
  simp [drop,Function.comp_def]

def Accept (Y M : Rows) (h p w : Nat) :=
  ∃ s r k, dad Y h p = some s ∧ IsPicked Y h p r ∧
    ¬ MatLT (output Y h p s r k) (cols M 0 w)

def ConeLT (M : Rows) (h : Nat) (b : Nat → Nat) (x y : Nat) :=
  Dict (localCode h (drop M x)) (b x) (localCode h (drop M y)) (b y)

def Block (M Y : Rows) (h p s : Nat) (b : Nat → Nat) (r : Nat) :=
  Dict (localCode h (drop M r)) (b r) (localCode h (drop Y s)) (p-s+1)

#print axioms programMatch
#print axioms targetMatch

theorem barrierWitness (can : Canonical Y h p) (e : dad Y h p = some s)
    (orig : Unchanged Y M h p) (pos : 0 < h) (pw : p < w)
    (sizes : Lengths M w b) (acc : Accept Y M h p w) :
    ∃ z, InR Y h p s z ∧ ConeLT M h b p z ∧
      ∀ r, InR Y h p s r → r < s → Block M Y h p s b r → r < z := by
  obtain ⟨a,z,k,q,pick,hit⟩ := acc
  have eq : a = s := Option.some.inj (q.symm.trans e)
  subst a
  have mz := pickIn e pick
  have u := mz.1.candidate can e
  rw [programMatch can e mz.1 orig,← targetMatch u.1 (Nat.le_of_lt pw)] at hit
  obtain ⟨a,xs,da,el,es⟩ := pick
  have eq : a = s := Option.some.inj (da.symm.trans e)
  subst a
  have ord := physicalOrdered Y h p s
  rw [el] at ord
  have eligible : ∀ y ∈ s::xs, Candidate Y h p y := fun _ m =>
    (physicalMem.mp (el.symm ▸ m)).1.candidate can e
  have nested : ∀ y ∈ s::xs, p-y+b p ≤ b y :=
    fun _ m => sizes.nested pw pos ((eligible _ m).original orig)
  have long : ∀ y ∈ s::xs, b p < b y := by
    intro y m
    have := nested y m
    have := (eligible _ m).1
    omega
  refine ⟨z,mz,?_,?_⟩
  · subst z
    exact (atSelected pos ord eligible orig (sizes.sub pw) b long (cols M 0 p)).mp ⟨k,hit⟩
  intro r incl early stop
  have member := physicalMem.mpr incl
  rw [el] at member
  have inTail := (List.mem_cons.mp member).resolve_left (Nat.ne_of_lt early)
  rw [← es]
  exact selectionBlock ord eligible inTail orig.pre
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (sizes.bound p pw).1)
      (nested _ member)) stop

#print axioms barrierWitness

end IHMS2.Copies
