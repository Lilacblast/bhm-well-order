import BHM.ArrayOrder
import BHM.OrdinaryCover

/-! The all-candidates ascent test and the selected-root test agree
    on every row that can receive a nonzero increment. -/
namespace BHM

open IHMS2 IHMS2.Columns IHMS2.Copies

variable {Y : Rows} {h p s r j x : Nat}

theorem ascending_iff_selected (m : r ∈ roots Y h p s) (d : j < h) :
    ascending Y h p s r j x ↔ r ∈ path Y (j+1) x := by
  constructor
  · rintro ⟨z,u,l,a⟩
    exact transit (priorRows (comparable (roots_mem.mp m).1 (roots_mem.mp u).1 l) d) a
  exact fun t => ⟨r,m,Nat.le_refl _,t⟩

theorem Pick.hits_selected (f : Pick Y h p s r) (d : j < h) :
    Engine.hits Y h p s r j x = true ↔ r ∈ path Y (j+1) x := by
  obtain ⟨xs,e,rfl⟩ := f
  rw [Engine.hits_eq]
  apply ascending_iff_selected _ d
  rw [e]
  exact scanMem _ _ _

open Engine in
theorem zeroReturnExample : Engine.Reach (some [[0],[1],[0],[0],[1]]) := by
  have e : [1,2,1,1,1,0].foldl step none = some [[0],[1],[0],[0],[1]] := by decide
  rw [←e]
  exact .more 0 (.more 1 (.more 1 (.more 1 (.more 2 (.more 1 .top)))))

end BHM
