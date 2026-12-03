import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135498_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 9]⟩], 16⟩

end PEqualNP.Outside.L_meta_135498_aux

theorem PEqualNP.Outside.L_meta_135498 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6123899543256856112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135498_aux.witness (by decide +kernel)
