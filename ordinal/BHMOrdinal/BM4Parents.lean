import Z2BM4.Source.Foundation.BMS.Generation
import BHM.EngineParents
import BHM.OrdinaryEmbedding

/- The GitHub BM4 reference algorithm on the original list representation.
   See README.md for the pinned revision and local compiler. -/
namespace IHMS2.BM4Bridge
open Columns Copies Spine Field Letter BHM.Ordinary BHM.Engine YesMetaZFC.BMS
variable {a b : BMSArray} {n x y z h j p s k i : Nat} {M : Rows}

abbrev decodeBM (a : BMSArray) := BHM.Engine.read a
abbrev fields (a : BMSArray) := rows (decodeBM a)

theorem rowValue (a : BMSArray) (x j : Nat) :
    fields a j x = (entry? a x j).getD 0 := by
  simp only [fields, rows, decodeBM, BHM.Engine.read, List.getElem?_map, entry?]
  cases a[x]? <;> rfl

theorem belowRows (u : UniformHeight n a) (e : n ≤ j) (x) : fields a j x = 0 := by
  rw [rowValue, entry?]
  cases v : a[x]? with
  | none => rfl
  | some col =>
    have len := u col (List.mem_of_getElem? v)
    change col[j]?.getD 0 = 0
    rw [List.getElem?_eq_none (by omega)]
    rfl

theorem entrySpec (u : UniformHeight n a) (l : x < a.length) (r : j < n) :
    entry? a x j = some (fields a j x) := by
  obtain ⟨v, e⟩ := exists_entry_of_uniformHeight u l r
  rw [rowValue, e]
  rfl

theorem chainEq (eq : ∀ t, t < a.length → YesMetaZFC.BMS.parent j a t = dad (fields a) j t)
    (l : x < a.length) (b : x ≤ k) :
    ancestorChain (YesMetaZFC.BMS.parent j a) x k = (past (fields a) (j+1) x).reverse := by
  induction k generalizing x with
  | zero =>
    have e : past (fields a) (j+1) x = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z m
      have := (pastMem.mp m).2
      omega
    rw [e]; rfl
  | succ k ih =>
    rw [ancestorChain, eq _ l]
    cases e : dad (fields a) j x with
    | none => rw [nonePast.mp e]; rfl
    | some y =>
      have t := (dadPath e).2
      rw [atDad e, pathEnd _ _ y, List.reverse_concat]
      exact congrArg (List.cons y) (ih (x:=y) (by omega) (by omega))

theorem dadMax :
    dad M j x = some y ↔ y ∈ past M j x ∧ M j y < M j x ∧
      ∀ t ∈ past M j x, M j t < M j x → t ≤ y := by
  rw [← BHM.Engine.parentEq, BHM.Engine.parent, pastWalk]
  have sort : (past M j x).reverse.Pairwise (fun a b => b < a) := by
    have e := ordered M j x
    rw [pathEnd] at e
    exact List.pairwise_reverse.mpr (List.pairwise_append.mp e).1
  constructor
  · intro eq
    obtain ⟨lt,l,r,d,first⟩ := List.find?_eq_some_iff_append.mp eq
    rw [d] at sort
    refine ⟨List.mem_reverse.mp (by rw [d]; simp),of_decide_eq_true lt,?_⟩
    intro t ht low
    have m := List.mem_reverse.mpr ht
    rw [d,List.mem_append,List.mem_cons] at m
    rcases m with h|rfl|h
    · have := first _ h
      simp [low] at this
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp (List.pairwise_append.mp sort).2.1).1 _ h)
  · rintro ⟨m,lt,mx⟩
    obtain ⟨l,r,d⟩ := List.append_of_mem (List.mem_reverse.mpr m)
    rw [d] at sort
    refine List.find?_eq_some_iff_append.mpr ⟨decide_eq_true lt,l,r,d,?_⟩
    intro t h
    have high : y < t := (List.pairwise_append.mp sort).2.2 t h y (by simp)
    have no : ¬ M j t < M j x := fun q =>
      Nat.not_le_of_lt high (mx _ (List.mem_reverse.mp (by rw [d]; simp [h])) q)
    simp [no]

theorem refParent (u : UniformHeight n a) (r : j < n) (l : x < a.length) :
    YesMetaZFC.BMS.parent j a x = dad (fields a) j x := by
  have aux {x t} (l : x < a.length) (ok : ∀ y, y < x → (parentEligible t a x y = true ↔
      y ∈ past (fields a) t x ∧ fields a t y < fields a t x)) :
      YesMetaZFC.BMS.parent t a x = dad (fields a) t x := by
    apply Option.ext
    intro y
    rw [parent_eq_some_iff,dadMax]
    exact ⟨fun ⟨_,b,e,m⟩ => ⟨((ok _ b).mp e).1,((ok _ b).mp e).2,fun t h v =>
        m _ (pastMem.mp h).2 ((ok _ (pastMem.mp h).2).mpr ⟨h,v⟩)⟩,
      fun ⟨h,v,m⟩ => ⟨l,(pastMem.mp h).2,(ok _ (pastMem.mp h).2).mpr ⟨h,v⟩,
        fun t b e => m _ ((ok _ b).mp e).1 ((ok _ b).mp e).2⟩⟩
  induction j generalizing x with
  | zero =>
    apply aux l
    intro y b
    simp [parentEligible,entrySpec u l r,entrySpec u (Nat.lt_trans b l) r,
      past,path,List.range_succ,b]
  | succ j ih =>
    apply aux l
    intro y b
    have walk := chainEq (a:=a) (j:=j) (fun t q => ih (by omega) q) l (Nat.le_refl _)
    simp [parentEligible,isAncestor,walk,entrySpec u l r,entrySpec u (Nat.lt_trans b l) r]

#print axioms refParent
end IHMS2.BM4Bridge
