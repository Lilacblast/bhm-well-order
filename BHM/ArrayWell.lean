import BHM.ArrayOrder

namespace BHM.Engine
open IHMS2 IHMS2.Columns IHMS2.Copies IHMS2.Spine
variable {M N : Rows} {L R : Matrix} {p n k i j b s r d t x y h u w m : Nat}
variable {a b' : Data} {X Y Z : Option Data}

abbrev Term := Subtype Displayed

def prec (x y : Term) := lt x.val y.val = true

def value (x : Term) : BHM.Term := ⟨decode x.val,(displayedIff.mp x.property).2.2⟩

theorem precValue (x y : Term) : prec x y ↔ BHM.smaller (value x) (value y) :=
  ltIff (displayedIff.mp x.property).1 (displayedIff.mp y.property).1

theorem valueInj {x y : Term} (e : value x = value y) : x = y := by
  obtain ⟨a,l,_⟩ := displayedIff.mp x.property
  obtain ⟨b,t,_⟩ := displayedIff.mp y.property
  have z := (canonicalEq a b).mpr (congrArg Subtype.val e)
  exact Subtype.ext (l.symm.trans (z.trans t))

theorem valueOnto (A : BHM.Term) : ∃ x, value x = A := by
  obtain ⟨X,m,e⟩ := reachIff.mp A.property
  exact ⟨⟨canonical X,X,m,rfl⟩,Subtype.ext ((canonicalRead X).trans e)⟩

theorem least (P : Term → Prop) (has : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x = y ∨ prec x y := by
  let S A := ∃ x, P x ∧ value x = A
  obtain ⟨x,m⟩ := has
  obtain ⟨_,⟨y,t,rfl⟩,min⟩ := BHM.leastTerm S ⟨_,x,m,rfl⟩
  exact ⟨y,t,fun z n => (min _ ⟨z,n,rfl⟩).imp valueInj (precValue y z).mpr⟩

theorem arrayWellOrder :
    WellFounded prec ∧ (∀ x, ¬prec x x) ∧
    (∀ x y z, prec x y → prec y z → prec x z) ∧
    (∀ x y, x = y ∨ prec x y ∨ prec y x) := by
  obtain ⟨wf,irr,tr,tri⟩ := BHM.standardWellOrder
  refine ⟨Subrelation.wf (fun {x y} => (precValue x y).mp) (InvImage.wf value wf),
    fun x l => irr _ ((precValue x x).mp l),?_,?_⟩
  · intro x y z a b
    exact (precValue x z).mpr (tr _ _ _ ((precValue x y).mp a) ((precValue y z).mp b))
  intro x y
  exact (tri (value x) (value y)).imp valueInj
    (Or.imp (precValue x y).mpr (precValue y x).mpr)

def fs (x : Term) (k : Nat) : Term :=
  ⟨canonical (step x.val k),by
    obtain ⟨p,_,m⟩ := displayedIff.mp x.property
    obtain ⟨a,b⟩ := stepStandard p m k
    exact displayedIff.mpr ⟨properCanonical a,
      (canonicalEq (properCanonical a) a).mpr (canonicalRead _),
      by rw [canonicalRead];exact b⟩⟩

theorem fsExact (x : Term) (k) :
    BHM.FS (value x).val k (value (fs x k)).val := by
  obtain ⟨p,_,m⟩ := displayedIff.mp x.property
  change BHM.FS (decode x.val) k (decode (canonical _))
  rw [canonicalRead]
  exact (stepCorrect p m k).2

theorem fsLess (x : Term) (k) (ne : x.val ≠ some []) : prec (fs x k) x := by
  apply (precValue _ _).mpr
  apply (fsExact x k).descends (value x).property
  intro e
  have a := (displayedIff.mp x.property).2.1
  exact ne (a.symm.trans ((canonicalEq (displayedIff.mp x.property).1
    (Y:=some []) reachZero.domain.1).mpr e))

#print axioms valueInj
#print axioms valueOnto
#print axioms least
#print axioms arrayWellOrder
#print axioms fsExact
#print axioms fsLess
end BHM.Engine
