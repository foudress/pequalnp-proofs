import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132207_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [14, 4]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132207_aux

theorem PEqualNP.Outside.L_meta_132207 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4933672496776323072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132207_aux.witness (by decide +kernel)
