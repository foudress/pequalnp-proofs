import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132399_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132399_aux

theorem PEqualNP.Outside.L_meta_132399 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369629823691163903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132399_aux.witness (by decide +kernel)
