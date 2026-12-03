import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135579_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135579_aux

theorem PEqualNP.Outside.L_meta_135579 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67554684012898976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135579_aux.witness (by decide +kernel)
