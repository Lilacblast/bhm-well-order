import BHM.BareLevel

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {T : Canvas} {x y z w h i k j m n : Nat} {a b : Rank} {A : Group}

theorem fromRoot (g : Geometry (h+1) P) (l : 0 < h) (e : P.exit h x) : P.T h x ≠ num 0 := by
  obtain ⟨u,p,f⟩ := g.get
  have reg := p.active.lower (show 1 ≤ h+1 by omega)
  have k : P.r ∈ path (keys (paint P.T u)) 1 x :=
    priorRows (e.asGate u).1 (by omega : 1 ≤ h)
  have m := ((f.tree reg x).mp ⟨reg.1,k,e.2.1⟩).2
  intro z
  apply p.positive.interior h (Nat.lt_succ_self h) x e.1 m (e.asGate u)
  simp [paint,z,render]

theorem groundKey (g : Geometry (h+1) P) : cols P.T h P.r = 1 := by
  have a : P.T h P.r = num 0 := g.base (Nat.lt_succ_self _)
  simp [cols,a]

variable {f : Nat → Site}

theorem upPack (l : 0 < h) (v : ∀ i, Domain m (h+1) (f i)) :
    Pack m h f (fun _ => False) (Images (Child (h+1)) f) := by
  refine ⟨fun i => (v i).1.prepare l,fun i => (v i).2,?_,?_⟩
  · intro i x Q e p u _
    have d := (v i).1.geo
    rw [groundKey d] at u
    exact fromRoot d l e (colsNum (by omega))
  intro i x Q s b onX q z t due
  have d := (((v i).1.prepare l).atPos onX.1).raise q.2.choose_spec q.1 z t due
  exact ⟨i,x,onX.1,onX.edge,d.1,q.2.choose,d.2⟩

theorem upStep (m) (l : 0 < h) : (layer m h).Up (layer m (h+1)) := by
  refine ⟨fun P d => ⟨d.1.small l (Nat.le_succ _),d.2⟩,fun _ _ v => v,?_⟩
  intro g v
  refine ⟨Peak h g,MarkPool m h,(upPack l v).high,markPoolWell m h,?_⟩
  rintro Q ⟨i,x,q,e,p⟩
  have d : Domain m (h+1) (g i) := v i
  have u := d.1.geo
  have ex := edgeExit e q.2.2
  have nonzero := fromRoot u l ex
  cases a : (g i).T h x with
  | num n =>
    have high : cols (g i).T h (g i).r < cols (g i).T h x := by
      have ne : n ≠ 0 := by intro eq;subst n;exact nonzero a
      rw [groundKey u];simp [cols,a];omega
    have now : (g i).on (h+1) x := ⟨u.first.2.2.1,(gateIff (l:=ex.1)).mpr ⟨ex.2.2,high⟩,q.2.2⟩
    obtain ⟨z,F,_⟩ := u.get
    have rise := (F.laws h l (Nat.lt_succ_self _)).rise F.active
      ((paintOn _ _ _ _).mpr now) (by rw [keyPaint];exact e)
    rw [keyPaint] at rise
    exact .inl ⟨i,x,⟨now,e.2.1,by omega⟩,p⟩
  | tag s n =>
    exact .inr ⟨⟨p.1,p.width.trans d.2⟩,s,n,(p.column (Nat.le_refl _)).trans a,
      d.1.paid l (Nat.lt_succ_self _) ex a _ p.bare⟩
  | star n =>
    obtain ⟨z,F,_⟩ := u.get
    have t := F.origin h x
    simp [paint,a,render,Field.raw] at t

#print axioms upStep
end IHMS2.Real
