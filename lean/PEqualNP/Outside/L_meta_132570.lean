import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132570_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132570_aux

theorem PEqualNP.Outside.L_meta_132570 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8390894890837475842 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132570_aux.witness (by decide +kernel)
