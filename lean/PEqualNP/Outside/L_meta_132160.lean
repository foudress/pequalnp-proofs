import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132160_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132160_aux

theorem PEqualNP.Outside.L_meta_132160 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746769859371530836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132160_aux.witness (by decide +kernel)
