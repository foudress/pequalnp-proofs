import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135121_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135121_aux

theorem PEqualNP.Outside.L_meta_135121 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6848288426937740970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135121_aux.witness (by decide +kernel)
