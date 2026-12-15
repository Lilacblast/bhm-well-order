import BHM.SelectedRoot
import BHM.OrdinaryEmbedding

/-! Two finite witnesses. The five-column example appears in §4 of
    https://zhuanlan.zhihu.com/p/2115534692132852534 . -/
namespace BHM

open IHMS2 IHMS2.Columns IHMS2.Copies

def zeroReturn : Matrix := Engine.read [[0],[1],[0],[0],[1]]

theorem zeroReturnStandard : Standard (some zeroReturn) :=
  zeroReturnExample.domain.2

/-- The two consecutive zero columns at 2 and 3 have traces with
    the wrong strict order for any ordinary-root expansion convention. -/
theorem zeroReturnNotOrdinary (f : Nat → Nat → Nat) : ¬ Ordinary.Term f zeroReturn := by
  intro t
  obtain ⟨M,g,_,e⟩ := Ordinary.backedIndex (p := 4) t.backed rfl
  have absent (x j : Nat) (a : x = 2 ∨ x = 3) : dad M j x = none := by
    have z : M j x = 0 := by
      rw [←e x (by omega) j]
      rcases a with rfl|rfl <;> cases j <;> rfl
    rw [(g.valid x).canon j x (Nat.le_refl _)] at z
    cases h : dad M j x with
    | none => rfl
    | some r => rw [h] at z;cases z
  have mate : Mate M 0 2 3 :=
    ⟨⟨by simp [path],(absent 2 0 (.inl rfl)).trans (absent 3 0 (.inr rfl)).symm⟩⟩
  have last : 0 < ptr M 0 4 := by
    have v : M 0 4 = 1 := (e 4 (by decide) 0).symm
    rw [(g.valid 4).canon 0 4 (Nat.le_refl _)] at v
    unfold ptr
    cases h : dad M 0 4 with
    | none => rw [h] at v;cases v
    | some r => exact Nat.succ_pos _
  apply g.all 3 0 2 mate
  refine ⟨1,0,⟨?_,fun _ l => by omega⟩,?_⟩
  · intro i l j
    have : i = 0 := by omega
    subst i
    simp [Copies.trace,ptr,absent 2 j (.inl rfl),absent 3 j (.inr rfl),edge,indexOf]
  change Field.lt (edge 2 (ptr M 0 3)) (edge 3 (ptr M 0 4))
  have v : ptr M 0 3 = 0 := indexNone.mpr (absent 3 0 (.inr rfl))
  rw [v]
  exact (edgeSign 3 0 _).2.mpr last

namespace Engine

def mixed : Data := [[0,0],[1,1],[1,0],[2,0]]

theorem mixedReach : Reach (some mixed) := by
  have e : [2,2,1,1,0,1,1,1,0,0].foldl step none = some mixed := by decide
  rw [←e]
  exact .more 0 (.more 0 (.more 1 (.more 1 (.more 1
    (.more 0 (.more 1 (.more 1 (.more 2 (.more 2 .top)))))))))

/-- The root is column one. Every index repeats both columns, including
    the entry in the second row that an upper-row equality test would lose. -/
theorem mixedStep (n : Nat) :
    step (some mixed) n =
      some ([[0,0],[1,1],[1,0]] ++ (List.replicate n [[1,1],[1,0]]).flatten) := by
  let M := rows (read mixed)
  have constant (i : Nat) : bx M 0 3 2 1 i = fun j t => M j (1+t) := by
    funext j t
    simp [bx]
  change some (pack 2 (emitBlocks M 0 3 2 1 n)) = _
  apply congrArg some
  unfold emitBlocks repeatBlocks pack
  rw [List.map_append,List.map_flatMap]
  simp only [constant]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,
        List.replicate_succ',List.flatten_append,List.flatten_singleton,
        ←List.append_assoc,←List.append_assoc,ih]
    rfl

end Engine
end BHM
