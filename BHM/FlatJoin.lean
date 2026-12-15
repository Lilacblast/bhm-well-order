import BHM.SelfInsertion

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {Y M N : Rows} {p r s h x j w d i : Nat}

structure Ready (M : Rows) (h p r : Nat) : Prop where
  early : r < p
  link : r ∈ path M h p
  floor : ∀ z ∈ path M h p, r ≤ z → M h r ≤ M h z

theorem Tmp.ready (m : Tmp M h p s r) (g : Solid M p) (e : dad M h p = some s) :
    Ready M h p r := by
  refine ⟨(m.candidate (g.canon h) e).1,m.2,?_⟩
  intro z a b
  rw [m.height (g.canon h) e]
  rcases (Nat.lt_or_ge s z).symm with c|c
  · exact (noDip ((g.shorter (Nat.le_of_lt (dadPath e).2)).canon h)
      (comparable a (ordinaryRoot e).1.2 c) b m.1).1
  exact Nat.le_of_lt (insideRank (dadPath e).1 a c)

theorem Mate.ready (m : Mate M h r p) (g : Solid M p) (l : r < p) :
    Ready M h p r := by
  refine ⟨l,m.chain.1,?_⟩
  intro z a b
  rw [m.chain.rank (g.canon h)]
  exact (noDip (g.canon h) a b m.chain.2).1

theorem Ready.move (u : Ready M h p r) (e : Ahead M N p h)
    (top : N h p = M h r) : Ready N h p r := by
  refine ⟨u.early,e.path ▸ u.link,?_⟩
  intro z a b
  rw [← e.1 r u.early]
  rcases Nat.lt_or_eq_of_le (pathLimit a) with c|c
  · rw [← e.1 z c]
    exact u.floor _ (e.path.symm ▸ a) b
  subst z;exact Nat.le_of_eq top.symm

theorem Ahead.dad (e : Ahead M N p h) (l : j < h) :
    Copies.dad M j p = Copies.dad N j p := by
  have u : Ahead M N p (j+1) := ⟨e.1,fun k a => e.2 k (by omega)⟩
  simp only [Copies.dad,u.path]

theorem Insert.solidHead (a : Insert M N r d h) (o : Ahead M N (r+d) h)
    (g : Solid M (r+d)) : Solid N (r+d) := by
  constructor
  intro j x b
  rcases Nat.lt_or_eq_of_le b with l|l
  · exact (o.1.solid l (g.shorter b)).canon j x (Nat.le_refl _)
  subst x
  rcases Nat.lt_or_ge j h with v|v
  · rw [← o.2 j v,← o.dad v,g.canon j _ b]
    cases z : dad M j (r+d) with
    | none => rfl
    | some y => simp [o.1 _ (dadPath z).2]
  exact a.upperCanon v ((g.shorter (Nat.le_add_right r d)).canon j)

def splice (Y : Rows) (h p r : Nat) : Rows := fun j x =>
  if x < p then Y j x else rebase (drop Y r) (p-r) h (drop Y r) j (x-p)

theorem splicePre (Y : Rows) (h p r) : SameUntil (splice Y h p r) Y p :=
  fun _ l _ => if_pos l

theorem spliceDrop (Y : Rows) (h p r) :
    drop (splice Y h p r) p = rebase (drop Y r) (p-r) h (drop Y r) := by
  funext j i
  simp [splice,drop,Nat.not_lt_of_ge (Nat.le_add_right p i)]


theorem joinAt (u : Ready M h p r) (j : Nat) :
    splice M h p r j p = if j < h then M j p else M j r := by
  have a := candidateOfPath u.link u.early
  have lp := Nat.le_of_lt a.1
  have form : splice M h p r j p =
      rebase (drop M r) (p-r) h (drop M r) j 0 := by simp [splice]
  rw [form]
  simp only [rebase,liveZero,and_true,delta,drop,Nat.add_zero,Nat.add_sub_of_le lp]
  split
  next l =>
    have hi := insideRank ((inDrop lp).mpr (a.2 j l)) (memLast M j p) a.1
    omega
  omega

theorem Ready.ahead (u : Ready M h p r) : Ahead M (splice M h p r) p h :=
  ⟨(splicePre _ _ _ _).flip,fun j l => by rw [joinAt u,if_pos l]⟩

theorem joinInsert (u : Ready M h p r) : Insert M (splice M h p r) r (p-r) h := by
  have l := u.early
  have q := Nat.le_of_lt l
  have se := u.ahead
  have b := u.move se (by rw [joinAt u,if_neg (Nat.lt_irrefl _)])
  refine ⟨Nat.sub_pos_of_lt l,fun _ t => se.1 _ (Nat.lt_trans t l),
    fun _ _ => se.1 r l _,?_,?_,?_⟩
  · rw [Nat.add_sub_of_le q];exact b.link
  · rw [Nat.add_sub_of_le q];exact b.floor
  intro j x a
  have v := inDrop (Y:=M) (j:=j) a
  have f : splice M h p r j (x+(p-r)) =
      rebase (drop M r) (p-r) h (drop M r) j (x-r) := by
    rw [splice, if_neg (by omega : ¬x+(p-r)<p),show x+(p-r)-p=x-r by omega]
  rw [f,Nat.add_sub_of_le q]
  by_cases low : j < h
  · simp [rebase,v,low,← se.2 _ low,delta,drop,Nat.add_sub_of_le q,Nat.add_sub_of_le a]
  simp [rebase,low,drop,Nat.add_sub_of_le a]

theorem spliceValid (g : Solid M p) (u : Ready M h p r) (base : Solid M (r+i)) :
    Solid (splice M h p r) (p+i) := by
  have l := u.early
  have a := joinInsert u
  have head := a.solidHead (by rw [Nat.add_sub_of_le (Nat.le_of_lt l)];exact u.ahead)
    (by rw [Nat.add_sub_of_le (Nat.le_of_lt l)];exact g)
  rw [show p+i = r+i+(p-r) by omega]
  exact a.extend head base

theorem spliceTrace (u : Ready M h p r) :
    trace (splice M h p r) h p = trace M h r := by
  have a := (joinInsert u).traceBase (Nat.le_refl h)
  rwa [Nat.add_sub_of_le (Nat.le_of_lt u.early)] at a

theorem smallTrace (g : Solid Y p) (e : dad Y h p = some s) (m : Tmp Y h p s r)
    (l : r < s) :
    small Y h p s r ↔ Loss (trace Y h r) (trace Y h s) (p-s+1) := by
  have sp := (dadPath e).2
  have a := m.ready g e
  have b := (ordinaryRoot e).1.ready g e
  have same : Ahead (splice Y h p r) (splice Y h p s) p h :=
    ⟨fun _ i _ => (a.ahead.1 _ i _).symm.trans (b.ahead.1 _ i _),
     fun _ i => (a.ahead.2 _ i).symm.trans (b.ahead.2 _ i)⟩
  have sign := alignedTrace (n:=p-s+1) same
    (fun i v => spliceValid g a (g.shorter (by omega)))
    (fun i v => spliceValid g b (g.shorter (by omega)))
  rw [spliceTrace a,spliceTrace b,spliceDrop,spliceDrop] at sign
  rw [sign,small,trial,trial,samePre,← ordinaryDict,lossDict (by omega)]
  simp only [Loss,LossAt,EarlierCode,ordinary,num.injEq,lt,First,SameUntil,and_assoc]

#print axioms smallTrace
end IHMS2.Copies
