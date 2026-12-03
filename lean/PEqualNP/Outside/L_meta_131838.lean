import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131838_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131838_aux

theorem PEqualNP.Outside.L_meta_131838 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4551519824092261408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131838_aux.witness (by decide +kernel)
