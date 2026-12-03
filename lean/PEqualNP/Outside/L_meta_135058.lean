import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135058_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [15, 1]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135058_aux

theorem PEqualNP.Outside.L_meta_135058 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8640981525006959808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135058_aux.witness (by decide +kernel)
