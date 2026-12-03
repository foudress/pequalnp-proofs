import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135116_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [15, 13]⟩], 16⟩

end PEqualNP.Outside.L_meta_135116_aux

theorem PEqualNP.Outside.L_meta_135116 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12586622666772621904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135116_aux.witness (by decide +kernel)
