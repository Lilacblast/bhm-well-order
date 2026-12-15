import BHM.World

namespace IHMS2.Marked
open Copies Spine Link Field

variable {T U : Sheet} {E : Layout} {h x y z r k i j s : Nat}

/-- On the active subtree, require genuine preorder intervals and
unit depth increments at every immediate child. -/
structure Shape (E : Layout) (T : Sheet) (r : Nat) : Prop where
  span : ∀ ⦃x⦄, support E T 1 r x → x + E.len x ≤ E.n
  tree : ∀ ⦃x⦄, support E T 1 r x → ∀ y,
    support E T 1 x y ↔ x ≤ y ∧ y < x + E.len x
  up : ∀ ⦃x y⦄, support E T 1 r x → y < E.n → Edge (keys T) 1 x y →
    keys T 0 y = keys T 0 x + 1

theorem support.down (p : support E T k r x) (q : support E T k x y) : support E T k r y :=
  ⟨p.1,transit p.2.1 q.2.1,q.2.2⟩

theorem Shape.sub (d : Shape E T r) (p : support E T 1 r x) : Shape E T x :=
  ⟨fun _ a => d.span (p.down a), fun _ a => d.tree (p.down a),
    fun _ _ a => d.up (p.down a)⟩

theorem Shape.mass (d : Shape E T r) (p : support E T 1 r x) : 0 < E.len x :=
  by have := ((d.tree p x).mp p.next).2;omega

theorem Shape.less (d : Shape E T r) (p : support E T 1 r x) (lt : r < x) :
    E.len x < E.len r := by
  have := d.mass p
  have q := (d.tree p (x + E.len x - 1)).mpr ⟨by omega,by omega⟩
  have l := ((d.tree p.self _).mp (p.down q)).2
  omega

theorem shapeSource {M : Rows} (d : BSource M E.n E.len) (r : Nat) :
    Shape E (encode M) r := by
  refine ⟨fun x p => (d.sizes.bound x p.2.2).2,fun x p => sizePath d p.2.2,?_⟩
  intro x y _ fit q
  have k := d.canon y fit 0 y (Nat.le_refl _)
  rw [(decodeEdge.mp q).dadEq] at k
  simp [keys,key,encode,k]

theorem internalPath (reg : regular T (h+1) r) (p : support E T 1 r x) :
    x ∈ path (keys (move T h r s)) 1 y ↔ x ∈ path (keys T) 1 y := by
  cases h with
  | zero => exact keepActive p.2.1 (reg _ (by omega))
  | succ h => rw [moveKept (by omega : 1 ≤ h+1)]

theorem Shape.moveShape (d : Shape E T r) (reg : regular T (h+1) r) :
    Shape E (move T h r s) r := by
  have same := supportKept (E:=E) (s:=s) reg (Nat.zero_le _)
  have recover (x) (p : support E (move T h r s) 1 r x) : support E T 1 r x := same ▸ p
  constructor
  · exact fun _ p => d.span (recover _ p)
  · intro x p y
    have a := recover x p
    rw [← d.tree a]
    exact ⟨fun q => ⟨a.next.1,(internalPath reg a).mp q.2.1,q.2.2⟩,
      fun q => ⟨p.next.1,(internalPath reg a).mpr q.2.1,q.2.2⟩⟩
  intro x y p fit e
  have a := recover x p
  have raw : Edge (keys T) 1 x y := by
    cases h with
    | zero => exact edgeBack a e
    | succ h =>
      simpa only [Edge,segment,moveKept (by omega : 1 ≤ h+1)] using e
  have b : support E T 1 r y := ⟨a.1,transit a.2.1 raw.1,fit⟩
  have l := d.up a fit raw
  have u := (shiftAmount (s:=s) a (Nat.zero_le h)).1
  have v := (shiftAmount (s:=s) b (Nat.zero_le h)).1
  omega

#print axioms shapeSource
#print axioms Shape.moveShape
end IHMS2.Marked
