import IHMS2.ProfileEntry

namespace IHMS2.Copies
open Spine

variable {M : Rows} {x y z r s h i j p k w : Nat} {b : Nat → Nat}

def Component (M : Rows) (h x p : Nat) :=
  x ∈ path M h p ∧ M h x = M h p ∧ TailEq M h x p ∧
    ∀ y ∈ path M h p, x ≤ y → M h x ≤ M h y

theorem promoted (m : x ∈ path M h p) (on : r ∈ path M (h+1) x)
    (hi : ∀ y ∈ path M h p, x < y → M h r < M h y) :
    r ∈ path M (h+1) p := by
  obtain ⟨t,e⟩ := before m
  have pw := ordered M h p
  rw [e,List.pairwise_append] at pw
  have a : Above (M h) (M h r) t := by
    intro y v
    exact hi y (e.symm ▸ List.mem_append_right _ v) (pw.2.2 _ (memLast _ _ _) _ v)
  have b : r ∈ path M h x := mem_of_records on
  obtain ⟨u,f⟩ := before b
  have d := ordered M h x
  rw [f,pathEnd M _ r,List.append_assoc,List.singleton_append,
    List.pairwise_append,List.pairwise_cons] at d
  rw [path,f,pathEnd M _ r,List.append_assoc,List.singleton_append] at on
  have ht := retainedBefore _ _ _ _
    (fun g => Nat.lt_irrefl _ (d.2.2 _ g _ List.mem_cons_self))
    (fun g => Nat.lt_irrefl _ (d.2.1.1 _ g)) on
  rw [path,e,f,pathEnd M _ r,List.append_assoc,List.append_assoc,
    List.singleton_append,survive _ _ (above_append.mpr ⟨ht,a⟩)]
  have root := memLast M (h+1) r
  rw [path,pathEnd M _ r] at root
  exact List.mem_append_left _ root

theorem matchComponent (g : Mountain M p) :
    Match M h x p ↔ Component M h x p := by
  constructor
  · intro d
    have a := d.chain.rank (g.canon h)
    exact ⟨d.chain.1,a,d.tail,fun y m l => a.symm ▸ (noDip (g.canon h) m l d.chain.2).1⟩
  rintro ⟨m,a,c,f⟩
  refine ⟨⟨m,?_⟩,c⟩
  have v := g.canon h x (pathLimit m)
  cases e : dad M h x with
  | none =>
    simp [e] at v
    exact (noParentZero (g.canon h) (Nat.le_refl _) (a.symm.trans v)).symm
  | some r =>
    simp [e] at v
    obtain ⟨q,l⟩ := dadPath e
    have on := promoted m q (fun y n b => by have := f y n (Nat.le_of_lt b); omega)
    exact (immediate (pastMem.mpr ⟨on,Nat.lt_of_lt_of_le l (pathLimit m)⟩) (by omega)).symm

#print axioms matchComponent

def SameLabel (M : Rows) (h x y : Nat) := M h x = M h y ∧ TailEq M h x y

def Observe (M : Rows) (h r x : Nat) :=
  Component M h r x ∧ r < x ∧
    ∀ y ∈ past M h x, r < y → ¬ SameLabel M h y x

theorem adjacent (g : Mountain M x) : Observe M h r x ↔ Nearest M h r x := by
  constructor
  · rintro ⟨m,l,t⟩
    refine ⟨(matchComponent g).mpr m,l,fun y n v => ?_⟩
    exact Nat.le_of_not_gt (fun lt =>
      t _ (pastMem.mpr ⟨n.chain.1,v⟩) lt ⟨n.chain.rank (g.canon h),n.tail⟩)
  intro near
  exact ⟨(matchComponent g).mp near.1,near.2.1,fun y m l q =>
    Nat.ne_of_gt (rankGap g near m l) q.1⟩

theorem onEntry (g : Mountain M x)
    (enter : past M h x = path M h r) (smaller : M h r < M h x) :
    FirstAt M h x := by
  intro z m l
  obtain ⟨_,a,_,high⟩ := (matchComponent g).mp m
  have early := pastMem.mpr ⟨m.chain.1,l⟩
  rw [enter] at early
  have mem : r ∈ path M h x := by
    rw [pathEnd M _ x,enter]
    exact List.mem_append_left _ (memLast _ _ _)
  have f := high r mem (pathLimit early)
  omega

theorem entrance (data : Source M w b) (fit : p < w)
    (enter : past M h x = path M h r) (small : M h r < M h x)
    (m : Component M h x p) : ¬ ConeLT M h b x p := by
  have xl := Nat.lt_of_le_of_lt (pathLimit m.1) fit
  exact firstBound data h p fit x ((matchComponent (data.mountain _ fit)).mpr m)
    (onEntry (data.mountain _ xl) enter small)

theorem observationRange (data : Source M w b) (ph : 0 < h) (pw : p < w)
    (step : Observe M h r x) (next : Component M h x p) (l : x < p)
    (floor : ∀ y ∈ past M h p, x ≤ y → SameLabel M h y p → ¬ ConeLT M h b y r) :
    ConeLT M h b p x := by
  have g := data.mountain p pw
  exact fullRange data ph pw ((adjacent (data.mountain _ (Nat.lt_trans l pw))).mp step)
    ((matchComponent g).mpr next) l (fun y m xl yl =>
      floor _ (pastMem.mpr ⟨m.chain.1,yl⟩) xl ⟨m.chain.rank (g.canon h),m.tail⟩)

#print axioms entrance
#print axioms observationRange

end IHMS2.Copies
