import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132368_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [12, 0]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132368_aux

theorem PEqualNP.Outside.L_meta_132368 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18397485887762648266 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132368_aux.witness (by decide +kernel)
