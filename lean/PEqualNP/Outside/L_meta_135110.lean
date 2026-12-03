import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135110_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [13, 6]⟩,
    ⟨.or, [13, 5]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 14]⟩,
    ⟨.and, [17, 7]⟩], 18⟩

end PEqualNP.Outside.L_meta_135110_aux

theorem PEqualNP.Outside.L_meta_135110 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16186148167863304396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135110_aux.witness (by decide +kernel)
