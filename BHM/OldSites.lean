import BHM.FlatChoice

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

theorem Ahead.mate (o : Ahead M N p h) (l : BeforeCell x j p h) :
    Mate M j u x ↔ Mate N j u x := by
  have eq : Copies.path M j x = Copies.path N j x ∧ Copies.dad M j x = Copies.dad N j x := by
    rcases l with f|⟨rfl,f⟩
    · exact ⟨o.1.pathAt f _,o.1.dadEq f _⟩
    exact ⟨(show Ahead M N x j from ⟨o.1,fun k v => o.2 k (by omega)⟩).path,o.dad f⟩
  by_cases up : u < p
  · constructor
    · intro a
      exact ⟨⟨eq.1 ▸ a.chain.1,(o.1.dadEq up _).symm.trans (a.chain.2.trans eq.2)⟩⟩
    intro a
    exact ⟨⟨eq.1.symm ▸ a.chain.1,(o.1.dadEq up _).trans (a.chain.2.trans eq.2.symm)⟩⟩
  unfold BeforeCell at l
  rcases Nat.eq_or_lt_of_le (by omega : x ≤ u) with a|a
  · subst u;exact iff_of_true (Mate.self _ _ _) (Mate.self _ _ _)
  exact iff_of_false (fun b => Nat.not_le_of_gt a b.le) (fun b => Nat.not_le_of_gt a b.le)

theorem Ahead.site (o : Ahead M N p h) (l : BeforeCell x j p h) (e : Site N j s x) :
    Site M j s x :=
  ⟨⟨(o.mate l).mpr e.near.1,e.near.2.1,fun u m => e.near.2.2 u ((o.mate l).mp m)⟩⟩

theorem Ahead.trace (o : Ahead M N p h) (l : BeforeCell x j p h) (u : s ≤ x) :
    EarlierCode (Copies.trace M j s) (Copies.trace N j s) (x-s) j := by
  refine ⟨fun _ b => traceEq o.1 (by unfold BeforeCell at l;omega),?_⟩
  intro k a
  rcases l with v|⟨rfl,v⟩
  · exact traceEq o.1 (by omega) _
  simp [Copies.trace,ptr,Nat.add_sub_of_le u,o.dad (show k < h by omega)]

theorem Ahead.barrier (o : Ahead M N p h) (l : BeforeCell x j p h)
    (us : u < s) (sx : s < x) :
    Loses (Copies.trace M j u) (bar M j s x) ↔ Loses (Copies.trace N j u) (bar N j s x) := by
  have twin : Twin (Copies.trace M j u) (Copies.trace N j u) (x-s+1) :=
    fun _ fit => traceEq o.1 (by unfold BeforeCell at l;omega)
  unfold bar
  rw [gateSame (o.trace l (Nat.le_of_lt sx))]
  exact ⟨fun t => ((gateLoss t).switch twin (fun _ _ _ => rfl)).whole,
    fun t => ((gateLoss t).switch twin.flip (fun _ _ _ => rfl)).whole⟩

theorem Ahead.choice (o : Ahead M N p h) (l : BeforeCell x j p h) (sx : s < x)
    (c : Choice N j s (bar N j s x) r) :
    Choice M j s (bar M j s x) r := by
  have b : BeforeCell s j p h := .inl (by unfold BeforeCell at l;omega)
  refine ⟨(o.mate b).mpr c.mem,c.base,?_,?_⟩
  · intro a u n t f v
    exact c.pass a u ((o.mate b).mp n) t f ((o.barrier l f sx).mp v)
  intro a u n t
  obtain ⟨v,m,w,d,e⟩ := c.cut a u ((o.mate b).mp n) t
  exact ⟨v,(o.mate b).mpr m,w,d,(o.barrier l (Nat.lt_of_lt_of_le d c.mem.le) sx).mpr e⟩

theorem Ahead.inherit (o : Ahead M N p h) (l : BeforeCell x j p h)
    (g : Solid M p) (v : Solid N p) (ltp : N h p < M h p)
    (old : GoodAt M x) (e : Site N j s x) (c : Choice N j s (bar N j s x) r) :
    ¬Loses (Copies.trace N j r) (Copies.trace N j x) := by
  have sx := e.near.2.1
  have rx := Nat.lt_of_le_of_lt c.mem.le sx
  have f := old j s (o.site l e) r (o.choice l sx c)
  have xp : x ≤ p := by unfold BeforeCell at l;omega
  have step : LossAt (Copies.trace N j x) (Copies.trace M j x) (p-x) h := by
    have nz : ¬(p-x = 0 ∧ h < j) := by unfold BeforeCell at l;omega
    refine ⟨⟨fun _ t => traceEq o.flip.1 (by omega),?_⟩,?_⟩
    · intro k a
      simp [Copies.trace,ptr,Nat.add_sub_of_le xp,o.dad a]
    simp only [Copies.trace,if_neg nz,Nat.add_sub_of_le xp]
    exact (edgeSign _ _ _).2.mpr ((o.flip.ptrSign (v.canon h) (g.canon h)).2.mpr ltp)
  have down : Loses (Copies.trace N j x) (Copies.trace M j x) := ⟨_,_,step⟩
  have same : EarlierCode (Copies.trace N j r) (Copies.trace M j r) (p-x+1) 0 :=
    ⟨fun _ t => traceEq o.flip.1 (by omega),fun _ a => by omega⟩
  intro bad
  have a := sandwichPrefix (fun d => bad.asym d) (noChain f (fun d => down.asym d)) same
  have b := sandwichPrefix (fun d => (bad.trans down).asym d) f same
  exact apart _ _ step.2 ((a.1 _ (Nat.lt_succ_self _) _).symm.trans (b.1 _ (Nat.lt_succ_self _) _))

#print axioms Ahead.inherit
end IHMS2.Copies
