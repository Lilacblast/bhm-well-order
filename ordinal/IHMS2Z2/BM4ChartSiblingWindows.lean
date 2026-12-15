import IHMS2Z2.BM4ChartSiblingOffsets

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

namespace Arithmetic
open Mirror FiniteRules
variable {D : Type}

open IHMS2.Copies IHMS2.Marked IHMS2.Field IHMS2.Field.Letter
open IHMS2.Spine IHMS2.Link

namespace Tables
variable (K : Tables)
variable {p q i j k h l w x y z n r : Nat}

theorem window (g : K.Geo w 1 p) (v : K.ops.kid 1 p x) :
    0 < K.ops.span p x ∧ x + K.ops.span p x ≤ K.ops.root p + K.ops.mass p := by
  have a := ((K.kidIff w ..).mp v).1
  have z : 0 < K.ops.span p x := g.2.mass a
  have t := (g.2.tree a (x + K.ops.span p x - 1)).mpr
    ⟨by omega,show _ < x + K.ops.span p x by omega⟩
  have y : x + K.ops.span p x - 1 < K.ops.root p + K.ops.mass p :=
    ((g.2.tree g.1.active _).mp (a.down t)).2
  exact ⟨z,by omega⟩

theorem neighbor (g : K.Geo w 1 p) (v : K.ops.kid 1 p x)
    (l : x + K.ops.span p x < K.ops.root p + K.ops.mass p) :
    K.ops.kid 1 p (x + K.ops.span p x) := by
  have s := (K.window g v).1
  have h : K.ops.root p < x := v.2.1
  have a := ((K.kidIff w ..).mp v).1
  have u := (g.2.tree g.1.active _).mpr ⟨by omega,l⟩
  refine ⟨(K.supportIff w ..).mpr u,show K.ops.root p < _ by omega,?_⟩
  intro z e r k
  have d : K.ops.root p < z := r
  have f : z < x + K.ops.span p x := k
  have m := (K.pathIff ..).mp e
  have t := (g.2.tree g.1.active z).mpr ⟨by omega,show z < K.ops.root p + K.ops.mass p by omega⟩
  have b : support (K.E w p) (K.T p) 1 z (x + K.ops.span p x) :=
    ⟨t.next.1,m,u.2.2⟩
  rcases Nat.lt_or_ge z x with q|q
  · have j := ((g.2.tree t _).mp b).2
    have y := (g.2.tree t x).mpr ⟨by omega,by omega⟩
    exact v.2.2 z ((K.pathIff ..).mpr y.2.1) r q
  exact (Nat.lt_irrefl _) ((g.2.tree a _).mp (((g.2.tree a z).mpr ⟨q,f⟩).down b)).2

private theorem enumerate (F : Nat → Prop) (r : Nat → Nat) (m : Nat)
    (step : ∀ x, F x → 0 < r x ∧ x + r x ≤ m ∧ (x + r x < m → F (x+r x)))
    (a d : Nat) (l : a + d = m) (t : a < m → F a) :
    ∃ (n : Nat) (u : Nat → Nat), u 0 = a ∧ u n = m ∧
      ∀ i, i < n → F (u i) ∧ u (i+1) = u i + r (u i) ∧ u (i+1) ≤ m ∧
        a ≤ u i ∧ ∀ j, j < i → u j < u i := by
  induction d using Nat.strongRecOn generalizing a with
  | ind d ih =>
    rcases Nat.eq_zero_or_pos d with z|z
    · exact ⟨0,fun _ => a,rfl,by change a = m;omega,fun i e => by omega⟩
    have h := t (by omega)
    obtain ⟨s,y,v⟩ := step a h
    obtain ⟨n,u,b,e,k⟩ := ih (d-r a) (by omega) (a+r a) (by omega) v
    refine ⟨n+1,(fun i => Nat.casesOn i a u),rfl,e,?_⟩
    intro i c
    cases i with
    | zero => exact ⟨h,b,show u 0 ≤ m by omega, Nat.le_refl _,fun j t => by omega⟩
    | succ i =>
      obtain ⟨o,w,p,mq,rq⟩ := k i (Nat.lt_of_succ_lt_succ c)
      refine ⟨o,w,p,show a ≤ u i by omega,?_⟩
      intro j jlt
      cases j with
      | zero => exact show a < u i by omega
      | succ j => exact rq j (Nat.lt_of_succ_lt_succ jlt)

theorem offsets (g : K.Geo w 1 p) : ∃ c, K.ops.panel p c := by
  let F := fun i => K.ops.kid 1 p (K.ops.root p+i)
  let r := fun i => K.ops.span p (K.ops.root p+i)
  let m := K.ops.mass p
  have u : 0 < m := g.2.mass g.1.active
  have first : 1 < m → F 1 := by
    intro z
    have v := (g.2.tree g.1.active _).mpr
      ⟨Nat.le_add_right _ 1,Nat.add_lt_add_left z (K.ops.root p)⟩
    exact ⟨(K.supportIff w ..).mpr v,Nat.lt_succ_self _,fun y _ a b =>
      Nat.not_le_of_gt (show K.ops.root p < y from a) (Nat.le_of_lt_succ b)⟩
  have step : ∀ i, F i → 0 < r i ∧ i + r i ≤ m ∧ (i + r i < m → F (i+r i)) := by
    intro i v
    obtain ⟨s,y⟩ := K.window g v
    change K.ops.root p + i + r i ≤ K.ops.root p + m at y
    refine ⟨s,by omega,fun t => ?_⟩
    unfold F
    rw [←Nat.add_assoc]
    exact K.neighbor g v (by change K.ops.root p + i + r i < K.ops.root p + m;omega)
  obtain ⟨n,f,a,z,l⟩ := enumerate F r m step 1 (m-1) (by omega) first
  obtain ⟨t,v⟩ := K.write (fun i j => if i = 0 ∧ j ≤ n then f j else 0) (n+1)
    (by intro i j h; rw [if_neg (by omega)])
  let c := K.join n t
  have sz : K.ops.one c = n := K.first ..
  have o (i) (b : i ≤ n) : K.ops.offset c i = f i := by
    change K.nth (K.two (K.join n t)) (K.join 0 i) = _
    rw [K.second,v,if_pos ⟨rfl,b⟩]
  refine ⟨c,?_⟩
  unfold Ops.panel
  rw [sz]
  refine ⟨(o 0 (Nat.zero_le _)).trans a,(o n (Nat.le_refl n)).trans z,?_⟩
  intro i e
  have el : i < n := e
  obtain ⟨v,w,s,_,h⟩ := l i el
  have k := o i (Nat.le_of_lt el)
  have q := o (i+1) el
  unfold Ops.childAt
  rw [k]
  refine ⟨v,q.trans w,show K.ops.offset c (i+1) < m+1 by rw [q];omega,?_⟩
  intro j b
  rw [o j (Nat.le_of_lt (Nat.lt_trans b el))]
  exact h j b

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.window
#print axioms Arithmetic.Tables.neighbor
#print axioms Arithmetic.Tables.offsets

end IHMS2.Internal.Chart
