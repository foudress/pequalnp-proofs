import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132212_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132212_aux

theorem PEqualNP.Outside.L_meta_132212 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12658509197017221674 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132212_aux.witness (by decide +kernel)
