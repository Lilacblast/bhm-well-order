import IHMS2.MaskExit

namespace IHMS2.Marked
open Copies Spine Field Letter Link

variable {T U : Sheet} {x y z r s h i j v k w t n m a b p : Nat}

/-- Every earlier column and the current column, up to but excluding
the specified row in each column, have no formal stop. -/
def ClearRows (T : Sheet) (k x i t : Nat) :=
  ∀ d, d ≤ t → ∀ j, j < i → Field.raw (code T k x j d)

theorem noStop (pos : 0 < key x') (eq : a' = num (level a')) (rx : Field.raw (relative (level x') a')) :
    key x' < key a' := by
  cases x' <;> cases a' <;> simp [key,level] at eq pos rx ⊢
  rename_i u v
  by_cases l : v ≤ u <;> simp [relative,Field.raw,l] at rx <;> omega

theorem ClearRows.active (none : ClearRows T k x i t) (lo : i ≤ k)
    (rx : regular T i x) (base : regular T i r)
    (on : r ∈ path (keys T) i (x+t)) (earlier : r ≤ x) :
    x ∈ path (keys T) i (x+t) := by
  induction i with
  | zero => simp [path];omega
  | succ i ih =>
    have prev := ih (fun d l j f => none d l j (by omega)) (by omega)
      (fun j p => rx j (by omega)) (fun j p => base j (by omega)) (mem_of_records on)
    have allHigher (v) (u : v ∈ path (keys T) i (x+t)) (lt : x < v) :
        keys T i x < keys T i v := by
      induction v using Nat.strongRecOn with
      | ind v ind =>
        have hall : gate (keys T) i x v := by
          refine ⟨comparable prev u (Nat.le_of_lt lt),?_⟩
          intro y g d l
          exact ind y l (transit g u) d
        have pos := Nat.lt_trans (base _ (Nat.lt_succ_self _))
          (insideRank on u (Nat.lt_of_le_of_lt earlier lt))
        have q := pathLimit u
        have c := none (v-x) (by omega) i (Nat.lt_succ_self _)
        have l : i < k := by omega
        have z : v-x ≠ 0 := by omega
        unfold code at c
        rw [if_pos l,if_neg z,show x+(v-x) = v by omega,if_pos hall] at c
        exact noStop (rx _ (Nat.lt_succ_self _)) (isNum pos) c
    exact keepRoot prev allHigher

theorem Remap.clear (u : Remap T U h i r s w)
    (a : w ∈ path (keys T) i x) (lo : i ≤ k)
    (rx : regular T i x) (base : regular T i r)
    (none : ClearRows T k x i t) : code U k x h t = code T k x h t := by
  apply u.codeEq a
  by_cases m : w ∈ path (keys T) i (x+t)
  · exact u.inside _ _ m
  rw [u.away _ m]
  have lt := Nat.lt_of_lt_of_le u.stem (pathLimit a)
  have no : ¬ gate (keys T) h r (x+t) := by
    intro g
    exact m (transit a (none.active lo rx base (priorRows g.1 u.le) (Nat.le_of_lt lt)))
  simp [move,no,show x+t ≠ r by omega]

theorem regularOf (a : regular T i r) (m : r ∈ path (keys T) i x) :
    regular T i x := by
  intro j l
  exact Nat.lt_of_lt_of_le (a j l) (baseLe (priorRows m l))

theorem clearMove (b : regular T (h+1) r)
    (a : r ∈ path (keys T) (h+1) x) (lo : h < k)
    (orig : plain T) (none : ClearRows T k x h t)
    (prev : ∀ d, d < t → Field.raw (code T k x h d)) :
    code (move T h r s) k x h t = transfer s (level (T h r)) (code T k x h t) := by
  by_cases e : t = 0
  · simp [code,e,lo,transfer]
  have p := Nat.pos_of_ne_zero e
  have pos := b h (Nat.lt_succ_self _)
  by_cases g : gate (keys T) h x (x+t)
  · exact atGate a pos p g lo orig
  have eq := offGate (k:=k) (s:=s) a pos p g
  rw [eq.1,eq.2]
  have l := pathLimit a
  have raw := orig h (x+t)
  have no : ¬ gate (keys T) h r (x+t) := by
    intro u
    have on := none.active (Nat.le_of_lt lo) (fun j d => regularOf b a j (by omega))
      (fun j d => b j (by omega)) u.1 l
    apply g
    refine ⟨on,?_⟩
    intro v m y z
    induction v using Nat.strongRecOn with
    | ind v ind =>
      have hall : gate (keys T) h x v := by
        refine ⟨comparable on m (Nat.le_of_lt y),?_⟩
        intro j b d c
        exact ind j c (transit b m) d (by omega)
      have posV := Nat.lt_trans pos (u.2 v m (by omega) z)
      have c := prev (v-x) (by omega)
      unfold code at c
      rw [if_pos lo,if_neg (show v-x ≠ 0 by omega),show x+(v-x) = v by omega,if_pos hall] at c
      exact noStop (regularOf b a h (Nat.lt_succ_self _)) (isNum posV) c
  simp [move,no,show x+t ≠ r by omega]
  cases d : T h (x+t) <;> simp [d,Field.raw,transfer] at raw ⊢

abbrev strand (F : Codes) (m j : Nat) := F (j % m) (j / m)

def run (f : Nat → Letter) (p : Nat) : Nat → List Letter
  | 0 => []
  | n+1 => f p :: run f (p+1) n

def ribbon (F : Codes) (m n : Nat) := run (strand F m) 0 (n*m)

theorem printed (F : Codes) (l : j < m) :
    strand F m (j+t*m) = F j t := by
  simp [strand,Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ (by omega : 0 < m),
    Nat.mod_eq_of_lt l,Nat.div_eq_of_lt l]

theorem inOrder (l : j < m) (q : t < p/m ∨ (t = p/m ∧ j < p%m)) :
    j+t*m < p := by
  have d := Nat.mod_add_div p m
  rw [Nat.mul_comm m] at d
  rcases q with b|⟨b,c⟩
  · have a := Nat.mul_le_mul_right m (Nat.succ_le_of_lt b)
    rw [Nat.succ_mul] at a
    omega
  rw [b];omega

def Visible (F : Codes) (m p : Nat) :=
  ∀ d, d < p → Field.raw (strand F m d)

theorem Visible.rows {F : Codes} (v : Visible F m p)
    (q : t < p/m ∨ (t = p/m ∧ j < p%m)) (l : j < m) : Field.raw (F j t) := by
  rw [← printed F l]
  exact v _ (inOrder l q)

theorem Visible.clear {T : Sheet} (v : Visible (code T k x) m p) (b : i ≤ p%m)
    (pos : 0 < m) : ClearRows T k x i (p/m) := by
  intro t q j l
  have lt := Nat.mod_lt p pos
  exact v.rows (by omega) (by omega)

def Echo (o : Option Nat) (a b : Letter) :=
  (Field.raw a ∧ hit o b = false ∧ a = b) ∨ (¬ Field.raw a ∧ hit o b = true)

theorem rawEcho {l : Letter} (a : old s l) (d : o = none ∨ o = some s) :
    Echo o l l := by
  rcases d with rfl|rfl <;> cases l <;> simp [Echo,hit,old,Field.raw] at * <;> omega

theorem transferEcho {l : Letter} (a : old s l) (b) :
    Echo (some s) l (transfer s b l) := by
  cases l with
  | star n => by_cases h : n ≤ b <;> simp [Echo,Field.raw,transfer,h,hit]
  | num n => exact rawEcho a (.inr rfl)
  | tag u n => exact rawEcho a (.inr rfl)

theorem clipRun {F G : Codes} {sch : Schedule}
    (eq : ∀ p, Visible F m p → Echo (sch p) (strand F m p) (strand G m p))
    (n) (p) (v : Visible F m p) :
    clip sch p (run (strand G m) p n) = clip base p (run (strand F m) p n) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have test (l) : hit (base p) l = true ↔ ¬ Field.raw l := by
      cases l <;> simp [hit,base,Field.raw]
    rw [run,run,clip,clip]
    rcases eq p v with ⟨a,b,c⟩|⟨a,b⟩
    · have next : Visible F m (p+1) := by
        intro u l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with d|d
        · exact v _ d
        subst u;exact a
      rw [if_neg (by simp [b]),if_neg (by simp [test,a]),c,ih _ next]
    rw [if_pos b,if_pos ((test _).mpr a)]

#print axioms clearMove
#print axioms clipRun

theorem shortMove (b : regular T (h+1) r) (orig : plain T) (stock : stocked T s)
    (a : r ∈ path (keys T) (h+1) x) (lo : h < k) (pos : 0 < m) (n) :
    cut m (h+1) s (clip base 0 (ribbon (code (move T h r s) k x) m n)) =
      clip base 0 (ribbon (code T k x) m n) := by
  have once (l) : cut m (h+1) s (clip base 0 l) = cut m (h+1) s l := by
    apply clipClip
    intro j l
    cases l <;> cases d : schedule m (h+1) s j <;> simp [hit,base]
  rw [once]
  unfold cut ribbon
  refine clipRun (fun p v => ?_) _ _ (fun _ l => False.elim (by omega))
  have lt := Nat.mod_lt p pos
  have old := stockedCode (k:=k) (x:=x) (j:=p%m) (t:=p/m) stock
  unfold strand
  rcases Nat.lt_trichotomy (p%m) h with q|q|q
  · rw [moveLow q];exact rawEcho old (.inr (by simp [schedule,show p%m < h+1 by omega]))
  · have prev (t) (l : t < p/m) : Field.raw (code T k x h t) :=
      v.rows (Or.inl l) (by omega)
    rw [q,clearMove b a lo orig (v.clear (by omega) pos) prev]
    rw [q] at old
    have d : schedule m (h+1) s p = some s := by simp [schedule,q]
    rw [d];exact transferEcho old _
  rw [higherCode (b h (by omega)) q a]
  exact rawEcho old (.inl (by simp [schedule,show ¬p%m < h+1 by omega]))

theorem Remap.short (u : Remap T U h i r s w) (stock : stocked T s)
    (a : w ∈ path (keys T) i x) (lo : i ≤ k)
    (rx : regular T i x) (baseR : regular T i r) (pos : 0 < m) (n) :
    clip base 0 (ribbon (code U k x) m n) = clip base 0 (ribbon (code T k x) m n) := by
  unfold ribbon
  refine clipRun (fun p v => ?_) _ _ (fun _ l => False.elim (by omega))
  have eq : code U k x (p%m) (p/m) = code T k x (p%m) (p/m) := by
    by_cases q : p%m = h
    · rw [q]
      exact u.clear a lo rx baseR (v.clear (q.symm ▸ u.le) pos)
    exact u.codeEq a (u.other _ _ q)
  unfold strand
  rw [eq];exact rawEcho (stockedCode stock) (.inl rfl)

#print axioms shortMove
#print axioms Remap.short

end IHMS2.Marked
