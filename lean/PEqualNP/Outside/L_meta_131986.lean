import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131986_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [16, 8]⟩], 17⟩

end PEqualNP.Outside.L_meta_131986_aux

theorem PEqualNP.Outside.L_meta_131986 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17868867128466784458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131986_aux.witness (by decide +kernel)
