import IHMS2.ShortFields

namespace IHMS2.Marked
open Copies Spine Field Letter Link

variable {T U : Sheet} {F G L M : Codes} {x y z r s h i j v k w t n m a b p : Nat}

def Prefix (f g : Nat → Letter) (p i : Nat) := ∀ j, p ≤ j → j < i → f j = g j

theorem lexRun (f g : Nat → Letter) (n b p) :
    Lex (run f p n) (run g p b) ↔
    (n < b ∧ Prefix f g p (p+n)) ∨
      ∃ i, p ≤ i ∧ i < p+n ∧ i < p+b ∧ Prefix f g p i ∧ lt (f i) (g i) := by
  induction n generalizing b p with
  | zero =>
    cases b <;> simp [run,Lex,Prefix]
    · intros;omega
    exact .inl (fun _ a c => False.elim (by omega))
  | succ n ih =>
    cases b with
    | zero => simp [run,Lex,Prefix];intros;omega
    | succ b =>
      rw [run,run,Lex,ih]
      have step (q) (l : p < q) : Prefix f g p q ↔ f p = g p ∧ Prefix f g (p+1) q := by
        constructor
        · exact fun m => ⟨m p (Nat.le_refl _) l,fun j x => m j (by omega)⟩
        rintro ⟨c,d⟩ j e t
        rcases Nat.eq_or_lt_of_le e with e|e
        · subst j;exact c
        exact d _ e t
      rw [show p+1+n = p+(n+1) by omega,show p+1+b = p+(b+1) by omega]
      constructor
      · rintro (u|⟨e,⟨l,d⟩|⟨i,x,y,z,w,r⟩⟩)
        · exact .inr ⟨p,by omega,by omega,by omega,fun _ a b => False.elim (by omega),u⟩
        · exact .inl ⟨by omega,(step _ (by omega)).mpr ⟨e,d⟩⟩
        exact .inr ⟨i,by omega,y,z,(step _ x).mpr ⟨e,w⟩,r⟩
      rintro (⟨l,d⟩|⟨i,x,y,z,w,r⟩)
      · have q := (step _ (by omega)).mp d
        exact .inr ⟨q.1,.inl ⟨by omega,q.2⟩⟩
      rcases Nat.eq_or_lt_of_le x with x|x
      · subst i;exact .inl r
      have q := (step _ x).mp w
      exact .inr ⟨q.1,.inr ⟨i,x,y,z,q.2,r⟩⟩

def Padded (F : Codes) (m : Nat) := ∀ t j, m ≤ j → F j t = num 0

def blank (T : Sheet) (m : Nat) := ∀ t j, m ≤ j → T j t = num 0

theorem blank.pad (a : blank T m) (km : k ≤ m) : Padded (code T k x) m := by
  intro t j l
  rw [rawGE (Nat.le_trans km l),a _ _ l]

#print axioms lexRun

theorem prefixEarlier (p : Nat) (pos : 0 < m) (pf : Padded F m) (pg : Padded G m) :
    Prefix (strand F m) (strand G m) 0 p ↔ EarlierCode F G (p/m) (p%m) := by
  constructor
  · intro u
    have low (t j) (l : j < m) (q : t < p/m ∨ t = p/m ∧ j < p%m) : F j t = G j t := by
      have d := u _ (Nat.zero_le _) (inOrder l q)
      rwa [printed F l,printed G l] at d
    constructor
    · intro t h j
      rcases Nat.lt_or_ge j m with y|y
      · exact low t j y (.inl h)
      rw [pf _ _ y,pg _ _ y]
    exact fun j h => low _ _ (Nat.lt_trans h (Nat.mod_lt _ pos)) (.inr ⟨rfl,h⟩)
  intro a q _ d
  have e : q/m ≤ p/m := Nat.div_le_div_right (Nat.le_of_lt d)
  rcases Nat.lt_or_eq_of_le e with f|f
  · exact a.1 _ f _
  have g := Nat.mod_add_div q m
  have r := Nat.mod_add_div p m
  rw [f] at g
  unfold strand;rw [f]
  exact a.2 _ (by omega)

theorem ribbonOrder (pos : 0 < m) (pf : Padded F m) (pg : Padded G m) :
    Lex (ribbon F m n) (ribbon G m b) ↔ Dict F n G b := by
  unfold ribbon
  rw [lexRun]
  simp only [Nat.zero_add,Nat.zero_le,true_and,prefixEarlier _ pos pf pg]
  have endPrefix : EarlierCode F G ((n*m)/m) ((n*m)%m) ↔ ∀ i, i < n → ∀ j, F j i = G j i := by
    simp [EarlierCode,Nat.mul_div_cancel _ pos]
  rw [endPrefix,Nat.mul_lt_mul_right pos]
  apply or_congr_right
  constructor
  · rintro ⟨p,l,d,e,f⟩
    exact ⟨p/m,p%m,(Nat.div_lt_iff_lt_mul pos).mpr l,(Nat.div_lt_iff_lt_mul pos).mpr d,e,f⟩
  rintro ⟨t,j,l,d,e,f⟩
  have h : j < m := by
    rcases Nat.lt_or_ge j m with q|q
    · exact q
    rw [pf _ _ q,pg _ _ q] at f
    exact False.elim (apart _ _ f rfl)
  refine ⟨j+t*m,?_,?_,?_,?_⟩
  · have q := Nat.mul_le_mul_right m l;rw [Nat.succ_mul] at q;omega
  · have q := Nat.mul_le_mul_right m d;rw [Nat.succ_mul] at q;omega
  · simpa [Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h] using e
  rw [printed _ h,printed _ h];exact f

#print axioms ribbonOrder

theorem swapped (e : Exact F G L M) : Exact G F M L := by
  intro t i p
  have u := e t i ⟨fun _ b _ => (p.1 _ b _).symm,fun _ b => (p.2 _ b).symm⟩
  refine ⟨⟨fun a => (u.1.mp a.symm).symm,fun a => (u.1.mpr a.symm).symm⟩,?_⟩
  constructor
  · intro h
    rcases total (L i t) (M i t) with a|b|b
    · exact False.elim (apart _ _ h (u.1.mpr a).symm)
    · exact False.elim (apart _ _ (tr h (u.2.mpr b)) rfl)
    exact b
  intro h
  rcases total (F i t) (G i t) with a|b|b
  · exact False.elim (apart _ _ h (u.1.mp a).symm)
  · exact False.elim (apart _ _ (tr h (u.2.mp b)) rfl)
  exact b

theorem ribbonPair (pos : 0 < m) (pf : Padded F m) (pg : Padded G m)
    (pl : Padded L m) (pm : Padded M m) (e : Exact F G L M) (n b) :
    (Lex (ribbon F m n) (ribbon G m b) ↔ Lex (ribbon L m n) (ribbon M m b)) ∧
    (Lex (ribbon G m b) (ribbon F m n) ↔ Lex (ribbon M m b) (ribbon L m n)) := by
  rw [ribbonOrder pos pf pg,ribbonOrder pos pl pm,ribbonOrder pos pg pf,ribbonOrder pos pm pl]
  exact ⟨e.dict,(swapped e).dict⟩

theorem blank.moveBlank (q : blank T m) (l : h < m) :
    blank (move T h r s) m := by
  intro z j u
  simp [move,show j ≠ h by omega,q _ _ u]

theorem blank.unveilBlank {a : Mask Nat} (q : blank T m) :
    blank (unveil T a) m := by
  intro z j u
  simp [unveil,q z j u,expose]

theorem everyOld (stock : stocked T s) (a) (n) (m) (x) (k) :
    ∀ c ∈ ribbon (code (unveil T a) k x) m n, old s c := by
  suffices ∀ len p c, c ∈ run (strand (code (unveil T a) k x) m) p len → old s c from
    this _ _
  intro len
  induction len with
  | zero => simp [run]
  | succ len ih =>
    intro p c u
    rw [run] at u
    rcases List.mem_cons.mp u with d|d
    · subst c;exact stockedCode (unveilStock stock)
    exact ih _ _ d

#print axioms ribbonPair

end IHMS2.Marked
