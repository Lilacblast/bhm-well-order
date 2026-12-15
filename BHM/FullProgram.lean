import BHM.WellOrder

namespace BHM
open IHMS2 IHMS2.Columns IHMS2.Copies
variable {M Y : Rows} {h p n s x y r k j v w : Nat} {L R : Matrix} {X T Z : Option Matrix}

theorem Next.unique (a : Next M p k L) (b : Next M p k R) : L = R := by
  cases a with
  | pop z =>
    cases b with
    | pop => rfl
    | copy h s r d => exact False.elim (Nat.ne_of_gt d.1 (z h))
  | copy h s r d e q =>
    cases b with
    | pop z => exact False.elim (Nat.ne_of_gt d.1 (z h))
    | copy j t u f g m =>
      have eq : h = j := Nat.le_antisymm
        (Nat.le_of_not_gt (fun l => Nat.ne_of_gt d.1 (f.2 _ l)))
        (Nat.le_of_not_gt (fun l => Nat.ne_of_gt f.1 (d.2 _ l)))
      subst j
      have same := Option.some.inj (e.symm.trans g)
      subst t
      obtain ⟨xs,ax,rfl⟩ := q
      obtain ⟨ys,ay,rfl⟩ := m
      have same := (List.cons.inj (ax.symm.trans ay)).2
      subst ys;rfl

theorem Invariant.next (g : Invariant L) (l : L.length = p+1) (k) :
    ∃ R, Next (rows L) p k R := by
  by_cases z : ∀ j, rows L j p = 0
  · exact ⟨_,.pop z⟩
  obtain ⟨M,v,o,c⟩ := g.index l
  obtain ⟨n,_,bound⟩ := shapeOf c
  rw [colsEnd] at bound
  have cut : ∀ j, n ≤ j → rows L j p = 0 := by
    intro j t
    rw [← o.data p (Nat.le_refl _)]
    exact bound _ (List.mem_append_right _ List.mem_cons_self) _ (by omega)
  obtain ⟨h,u,low⟩ := leastWitness (p:=fun h => ∀ j, h ≤ j → rows L j p = 0) ⟨n,cut⟩
  cases h with
  | zero => exact False.elim (z (fun j => u j (Nat.zero_le _)))
  | succ h =>
    have a : 0 < rows L h p := by
      apply Nat.pos_of_ne_zero;intro e
      apply Nat.not_succ_le_self h
      apply low
      intro j t
      rcases Nat.eq_or_lt_of_le t with rfl|b
      · exact e
      exact u j b
    have eq := o.parent (Nat.le_refl p) h
    have can := (v.valid p).canon (h+1)
    cases d : dad (rows L) h p with
    | none =>
      have b := can p (Nat.le_refl _)
      rw [eq,d,o.data _ (Nat.le_refl _)] at b
      exact False.elim (Nat.ne_of_gt a b)
    | some s =>
      obtain ⟨xs,b⟩ := bhRootsFirst can (eq.trans d)
      rw [o.rootList (v.valid _) d] at b
      exact ⟨_,.copy h s _ ⟨a,u⟩ d ⟨xs,b,rfl⟩⟩

theorem Invariant.less (g : Invariant L) (l : L.length = p+1)
    (t : Next (rows L) p n R) : MatLT R L := by
  obtain ⟨M,v,o,_⟩ := g.index l
  have f := o.prefix (Nat.le_refl (p+1))
  have eq : cols (rows L) 0 (p+1) = L := by rw [← l,rowsCols]
  rw [eq] at f
  rw [← number_strict 0,f,colsEnd]
  cases t with
  | pop z =>
    rw [o.prefix (by omega : p ≤ p+1)]
    simpa using (samePre (cols M 0 p) (N:=[fun j => M j p])).mpr MatLT.shorter
  | copy h s r a e pick =>
    have d := (o.parent (Nat.le_refl _) _).trans e
    have u := (o.pick (v.valid _) e pick).tmp
    rw [o.expands (v.valid _) e u,output,samePre]
    cases n*(p-r) with
    | zero => exact .shorter
    | succ t =>
      rw [stepCols,blockFirst (v.valid _) d u]
      apply MatLT.first
      refine ⟨h+1,fun j b => if_pos b,?_⟩
      change rootCopy (h+1) _ _ (h+1) < M (h+1) p
      rw [rootCopy,if_neg (Nat.lt_irrefl _),zeroDelta ((v.valid p).canon _) d u]
      exact Nat.lt_succ_self _

theorem Standard.exists (a : Standard X) (k : Nat) : ∃ Y, FS X k Y := by
  cases X with
  | none => exact ⟨_,.limit k⟩
  | some L =>
    cases L with
    | nil => exact ⟨_,.zero k⟩
    | cons x xs =>
      obtain ⟨R,r⟩ := Invariant.next a.valid (p:=xs.length) rfl k
      exact ⟨_,.expand rfl r⟩

theorem FS.unique (a : FS X k T) (b : FS X k Z) : T = Z := by
  cases a with
  | limit => cases b;rfl
  | zero => cases b with
    | zero => rfl
    | expand l => simp at l
  | @expand L p k R l t =>
    cases b with
    | zero => simp at l
    | @expand _ q _ T r f =>
      obtain rfl : p = q := Nat.succ.inj (l.symm.trans r)
      rw [t.unique f]

theorem FS.descends (a : FS X k T) (mem : Standard X) (nz : X ≠ some []) :
    Earlier T X := by
  cases a with
  | limit => trivial
  | zero => contradiction
  | expand l t => exact Invariant.less mem.valid l t


theorem FS.totalUnique (m : Standard X) (k : Nat) :
    ∃ t, FS X k t ∧ ∀ u, FS X k u → t = u := by
  obtain ⟨t,e⟩ := m.exists k
  exact ⟨t,e,fun _ => e.unique⟩

#print axioms FS.totalUnique
#print axioms FS.descends
#print axioms standardWellOrder
end BHM
