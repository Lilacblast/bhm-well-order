import Std

/- Nearest strictly smaller parents, given an entire path in the
previous parent tree. The path runs from the outer root to the target.
For support tests the key of any blocked field is 0, that of an
ordinary natural n is n+1. -/
namespace IHMS2.Spine

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}

def Above (f : X → Nat) (n : Nat) (p : List X) := ∀ x, x ∈ p → n < f x

instance (f : X → Nat) (n : Nat) (p : List X) : Decidable (Above f n p) :=
  inferInstanceAs (Decidable (∀ x ∈ p, n < f x))

/-- Keep strict suffix minima in their original order. -/
def records (f : X → Nat) : List X → List X
  | [] => []
  | x::p => if Above f (f x) p then x::records f p else records f p

theorem mem_of_records {f : X → Nat} {x p} (h : x ∈ records f p) : x ∈ p := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    rw [records] at h
    split at h
    · exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right ih)
    exact List.mem_cons_of_mem _ (ih h)

theorem above_append {f : X → Nat} {n p q} :
    Above f n (p ++ q) ↔ Above f n p ∧ Above f n q := by
  simp only [Above,List.mem_append,or_imp,forall_and]

theorem above_cons {f : X → Nat} {n x p} :
    Above f n (x::p) ↔ n < f x ∧ Above f n p := by
  unfold Above; simp

def WeakAbove (f : X → Nat) (n : Nat) (p : List X) := ∀ x, x ∈ p → n ≤ f x

/-- A return at or below the earlier base simultaneously removes the base
and every intermediate vertex. Tests on the earlier prefix are unchanged. -/
theorem eraseBlock {f : X → Nat} (pre mid : List X) (cut : X) (post : List X)
    (high : WeakAbove f (f cut) mid) :
    records f (pre ++ mid ++ cut::post) = records f (pre ++ cut::post) := by
  induction pre with
  | nil =>
    simp only [List.nil_append]
    induction mid with
    | nil => rfl
    | cons v mid ih =>
      have no : ¬ Above f (f v) (mid ++ cut::post) :=
        fun a => Nat.not_lt_of_le (high v List.mem_cons_self) (a cut (by simp))
      rw [List.cons_append,records,if_neg no]
      exact ih (fun x m => high _ (List.mem_cons_of_mem _ m))
  | cons v pre ih =>
    have iff : Above f (f v) (pre ++ mid ++ cut::post) ↔
        Above f (f v) (pre ++ cut::post) := by
      simp only [above_append,above_cons]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,
        fun x m => Nat.lt_of_lt_of_le h.2.1 (high x m)⟩,h.2⟩⟩
    simp only [List.cons_append,records,iff,ih]

/-- If the extension remains above the endpoint, both retained lists simply join. -/
theorem survive {f : X → Nat} (pre : List X) (x : X) {p}
    (a : Above f (f x) p) :
    records f (pre ++ x::p) = records f (pre ++ [x]) ++ records f p := by
  induction pre with
  | nil =>
    have e : Above f (f x) [] := by simp [Above]
    simp only [List.nil_append,records,if_pos a,if_pos e,List.cons_append]
  | cons v pre ih =>
    have iff : Above f (f v) (pre ++ x::p) ↔ Above f (f v) (pre ++ [x]) := by
      simp only [above_append,above_cons]
      exact ⟨fun h => ⟨h.1,h.2.1,by simp [Above]⟩,fun h => ⟨h.1,h.2.1,
        fun t m => Nat.lt_trans h.2.1 (a t m)⟩⟩
    simp only [List.cons_append,records,iff,ih]; split <;> rfl

#print axioms eraseBlock
#print axioms survive

theorem singleton (f : X → Nat) (x) : records f [x] = [x] := by
  simp [records,Above]

/-- The recursion for the nearest strictly smaller ancestor is exact. -/
theorem nearest (f : X → Nat) (pre : List X) (y) (mid : List X) (x)
    (low : f y < f x) (block : WeakAbove f (f x) mid) :
    records f ((pre ++ [y]) ++ mid ++ [x]) = records f (pre ++ [y]) ++ [x] := by
  rw [eraseBlock _ _ _ _ block]
  have above : Above f (f y) [x] := by simp [Above,low]
  rw [List.append_assoc]
  exact (survive pre y above).trans (by rw [singleton])

theorem noParent (f : X → Nat) (mid : List X) (x)
    (block : WeakAbove f (f x) mid) : records f (mid ++ [x]) = [x] :=
  (eraseBlock [] mid x [] block).trans (singleton _ _)

theorem mapRecords (p : List X) (g : X → Y) (f : Y → Nat) :
    (records (fun x => f (g x)) p).map g = records f (p.map g) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have iff : Above f (f (g x)) (p.map g) ↔ Above (fun t => f (g t)) (f (g x)) p := by
      simp [Above]
    simp only [List.map_cons,records,iff]; split <;> simp [ih]

/-- Offsets in the supported part determine *the addresses* of the next
parent list. A common shift need not preserve labels at other heights. -/
theorem recordsOn {p : List X} {f g : X → Nat}
    (eq : ∀ x, x ∈ p → ∀ y, y ∈ p → (f x < f y ↔ g x < g y)) :
    records f p = records g p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have iff : Above f (f x) p ↔ Above g (g x) p :=
      forall_congr' fun y => forall_congr' fun my =>
        eq x List.mem_cons_self y (List.mem_cons_of_mem x my)
    have recEq := ih (fun a ma b mb =>
      eq a (List.mem_cons_of_mem x ma) b (List.mem_cons_of_mem x mb))
    simp only [records,iff,recEq]

theorem activePair {p : List (X × Y)} {f : X → Nat} {g : Y → Nat} {a b}
    (positive : ∀ v ∈ p, a < f v.1 ∧ b < g v.2 ∧ f v.1 - a = g v.2 - b) :
    ∃ q : List (X × Y), records f (p.map Prod.fst) = q.map Prod.fst ∧
      records g (p.map Prod.snd) = q.map Prod.snd ∧ ∀ v ∈ q, v ∈ p := by
  have eq : records (fun t : X × Y => f t.1) p =
      records (fun t => g t.2) p := by
    apply recordsOn
    intro s ms t mt
    have hs := positive s ms
    have ht := positive t mt
    omega
  refine ⟨records (fun t => f t.1) p,(mapRecords _ _ _).symm,?_,
    fun _ m => mem_of_records m⟩
  rw [eq,mapRecords]

theorem mappedAbove {p : List X} {q : List Y} {f : X → Z} {g : Y → Z}
    (r : Z → Nat) (same : p.map f = q.map g) (n : Nat) :
    Above (fun x => r (f x)) n p ↔ Above (fun y => r (g y)) n q := by
  have eq : Above r n (p.map f) ↔ Above r n (q.map g) := by rw [same]
  simpa [Above] using eq

theorem pairedRecords {p : List X} {q : List Y} {f : X → Z} {g : Y → Z}
    (r : Z → Nat) (same : p.map f = q.map g) :
    (records (fun x => r (f x)) p).map f = (records (fun y => r (g y)) q).map g := by
  rw [mapRecords,mapRecords,same]

#print axioms nearest
#print axioms activePair

def raw (f : X → Nat) (key : X → Z) (x : X) := (f x,key x)

/-- On a matched lower path, before the first exit only the offset is
needed. At and after the exit all higher fields of interest are raw. -/
def trace (f : X → Nat) (key : X → Z) (a : Nat) : List X → List (Nat ⊕ (Nat × Z))
  | [] => []
  | x::p =>
    if a < f x then .inl (f x - a) :: trace f key a p
    else ((x::p).map (raw f key)).map Sum.inr

theorem rawInject {p q : List (Nat × Z)}
    (h : p.map (Sum.inr (α:=Nat)) = q.map Sum.inr) : p = q := by
  induction p generalizing q with
  | nil => simpa using h.symm
  | cons x p ih =>
    cases q with
    | nil => contradiction
    | cons y q =>
      simp only [List.map_cons,List.cons.injEq,Sum.inr.injEq] at h
      rw [h.1,ih h.2]

/-- The result of agreeing on the local normalized trace at a lower cut:
either both paths are active, or the same absolute return is reached and
the paths agree in the raw projection from there onwards. -/
theorem firstReturn {f : X → Nat} {g : Y → Nat} {key : X → Z} {key' : Y → Z}
    {a b} {p : List X} {q : List Y}
    (same : trace f key a p = trace g key' b q) (exits : ¬ Above f a p) :
    ∃ u v x y r s, p = u ++ x::r ∧ q = v ++ y::s ∧
      Above f a u ∧ Above g b v ∧ f x ≤ a ∧ g y ≤ b ∧ f x = g y ∧
      (x::r).map (raw f key) = (y::s).map (raw g key') := by
  induction p generalizing q with
  | nil => exact False.elim (exits (by simp [Above]))
  | cons x p ih =>
    cases q with
    | nil =>
      rw [trace,trace] at same
      split at same <;> contradiction
    | cons y q =>
      rw [trace,trace] at same
      split at same <;> split at same
      · rename_i hx hy
        have tail := (List.cons.inj same).2
        have notTail : ¬ Above f a p := fun m => exits (above_cons.mpr ⟨hx,m⟩)
        obtain ⟨u,v,w,z,r,s,hp,hq,hu,hv,l,m,e,t⟩ := ih tail notTail
        exact ⟨x::u,y::v,w,z,r,s,by rw [hp,List.cons_append],by rw [hq,List.cons_append],
          above_cons.mpr ⟨hx,hu⟩,above_cons.mpr ⟨hy,hv⟩,l,m,e,t⟩
      · simp at same
      · simp at same
      rename_i hx hy
      have eq := rawInject same
      have e := congrArg Prod.fst (List.cons.inj eq).1
      exact ⟨[],[],x,y,p,q,rfl,rfl,by simp [Above],by simp [Above],
        Nat.le_of_not_lt hx,Nat.le_of_not_lt hy,e,eq⟩

theorem weakJoin {f : X → Nat} {n p q}
    (a : WeakAbove f n p) (b : WeakAbove f n q) : WeakAbove f n (p ++ q) := by
  intro x h
  exact (List.mem_append.mp h).elim (a x) (b x)

/-- The two bases can differ. Each segment from the shared prefix to
its base is above the *smaller* base. A return equal to it still erases
both segments, since parents must be strictly lower. -/
theorem coalesce (f : X → Nat) (key : X → Z) (pre left right : List X)
    {p q : List X} {a b} (ab : a ≤ b)
    (hl : WeakAbove f a left) (hr : WeakAbove f a right)
    (same : trace f key a p = trace f key b q)
    (exits : ¬ Above f a p) :
    (records f (pre ++ left ++ p)).map (raw f key) =
      (records f (pre ++ right ++ q)).map (raw f key) := by
  obtain ⟨u,v,x,y,r,s,hp,hq,hu,hv,l,_,e,t⟩ := firstReturn same exits
  have al : WeakAbove f (f x) (left ++ u) :=
    weakJoin (fun z m => Nat.le_trans l (hl z m))
      (fun z m => Nat.le_trans l (Nat.le_of_lt (hu z m)))
  have ar : WeakAbove f (f y) (right ++ v) := by
    rw [← e]
    exact weakJoin (fun z m => Nat.le_trans l (hr z m))
      (fun z m => Nat.le_trans l (Nat.le_trans ab (Nat.le_of_lt (hv z m))))
  rw [hp,hq,← List.append_assoc,← List.append_assoc (pre ++ right),
    List.append_assoc pre left u,List.append_assoc pre right v,
    eraseBlock pre _ x r al,eraseBlock pre _ y s ar]
  have eq : (pre ++ x::r).map (raw f key) = (pre ++ y::s).map (raw f key) := by
    rw [List.map_append,List.map_append,t]
  exact pairedRecords Prod.fst eq

#print axioms firstReturn
#print axioms coalesce

/-- Apply any number of higher rows. A blocked key need not define a
continuing active path: loss of the global root is permanent. -/
def route (key : X → Z) : List (Z → Nat) → List X → List X
  | [], p => p
  | r::rs, p => route key rs (records (fun x => r (key x)) p)

theorem routeSub {key : X → Z} {rows p x} (m : x ∈ route key rows p) : x ∈ p := by
  induction rows generalizing p with
  | nil => exact m
  | cons r rs ih => exact mem_of_records (ih m)

theorem routeEqual {p : List X} {q : List Y} {f : X → Z} {g : Y → Z}
    (same : p.map f = q.map g) (rows : List (Z → Nat)) :
    (route f rows p).map f = (route g rows q).map g := by
  induction rows generalizing p q with
  | nil => exact same
  | cons r rs ih => exact ih (pairedRecords r same)

theorem routeReturn (f : X → Nat) (key : X → Z) (pre left right : List X)
    {p q : List X} {a b} (ab : a ≤ b)
    (hl : WeakAbove f a left) (hr : WeakAbove f a right)
    (same : trace f key a p = trace f key b q) (exits : ¬ Above f a p)
    (rows : List ((Nat × Z) → Nat)) :
    (route (raw f key) rows (records f (pre ++ left ++ p))).map (raw f key) =
    (route (raw f key) rows (records f (pre ++ right ++ q))).map (raw f key) :=
  routeEqual (coalesce f key pre left right ab hl hr same exits) rows

/-- Used for the old outlet test. If the projection includes a bit
indicating a physical exterior vertex, its membership is the same. -/
theorem presence {f : X → Z} {p q : List X} (same : p.map f = q.map f)
    (bit : Z → Bool) (w : X) (exactBit : ∀ x, bit (f x) = true ↔ x = w) :
    w ∈ p ↔ w ∈ q := by
  have claim (t : List X) : w ∈ t ↔ true ∈ (t.map f).map bit := by
    simp [List.mem_map,exactBit]
  rw [claim p,claim q,same]

/-- The right-minimum rule also aligns the case of a same-height return:
the earlier occurrence is erased by the later one, and the two retained
endpoints have identical projected data. -/
theorem equalReturn (f : X → Nat) (key : X → Z) (pre mid : List X)
    (x y : X) (p q : List X) (eq : f x = f y)
    (high : WeakAbove f (f x) mid) (rawEq : (x::p).map (raw f key) = (y::q).map (raw f key))
    (rows : List ((Nat × Z) → Nat)) :
    (route (raw f key) rows (records f (pre ++ x::p))).map (raw f key) =
    (route (raw f key) rows (records f (pre ++ (x::mid) ++ y::q))).map (raw f key) := by
  have bound : WeakAbove f (f y) (x::mid) := by
    rw [← eq]
    intro v m
    rcases List.mem_cons.mp m with e|l
    · subst v; exact Nat.le_refl _
    exact high _ l
  rw [eraseBlock pre _ y q bound]
  have same : (pre ++ x::p).map (raw f key) = (pre ++ y::q).map (raw f key) := by
    rw [List.map_append,List.map_append,rawEq]
  exact routeEqual (pairedRecords Prod.fst same) rows

#print axioms routeReturn
#print axioms presence
#print axioms equalReturn

theorem atRoot (f : X → Nat) (root : X) (p : List X) (fresh : root ∉ p) :
    root ∈ records f (root::p) ↔ Above f (f root) p := by
  rw [records]
  split
  · simp [*]
  rename_i off
  have no : root ∉ records f p := fun m => fresh (mem_of_records m)
  simp [off,no]

/-- If an outlet is not on the current lower spine, temporarily changing
any fields at positions below that outlet in the lower parent tree cannot
change the remaining computation. -/
theorem ignoreOffPath (p : List X) {f g : X → Z}
    (agree : ∀ x ∈ p, f x = g x) (rows : List (Z → Nat)) :
    route f rows p = route g rows p := by
  induction rows generalizing p with
  | nil => rfl
  | cons r rows ih =>
    have eq : records (fun x => r (f x)) p = records (fun x => r (g x)) p := by
      apply recordsOn
      intro x mx y my
      rw [agree x mx,agree y my]
    simp only [route,eq]
    exact ih _ (fun x m => agree x (mem_of_records m))

theorem rootPersists (key : X → Z) (root : X) (p : List X) (fresh : root ∉ p)
    (r : Z → Nat) (rows : List (Z → Nat)) :
    root ∈ route key (r::rows) (root::p) ↔
      Above (fun x => r (key x)) (r (key root)) p ∧
      root ∈ route key rows (root::records (fun x => r (key x)) p) := by
  rw [route]
  constructor
  · intro h
    have on := (atRoot _ _ _ fresh).mp (routeSub h)
    exact ⟨on,by rw [records,if_pos on] at h; exact h⟩
  rintro ⟨on,h⟩
  rw [records,if_pos on]
  exact h

#print axioms rootPersists
#print axioms ignoreOffPath

end IHMS2.Spine
