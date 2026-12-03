import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135636_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135636_aux

theorem PEqualNP.Outside.L_meta_135636 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217241644342050577 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135636_aux.witness (by decide +kernel)
