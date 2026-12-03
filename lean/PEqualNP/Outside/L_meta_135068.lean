import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135068_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135068_aux

theorem PEqualNP.Outside.L_meta_135068 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17202344004993747385 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135068_aux.witness (by decide +kernel)
