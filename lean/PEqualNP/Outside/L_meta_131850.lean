import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131850_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131850_aux

theorem PEqualNP.Outside.L_meta_131850 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838267921203367036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131850_aux.witness (by decide +kernel)
