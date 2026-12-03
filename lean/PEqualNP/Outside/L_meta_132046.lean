import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132046_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [13, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [15, 10]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132046_aux

theorem PEqualNP.Outside.L_meta_132046 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6911348582582878400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132046_aux.witness (by decide +kernel)
