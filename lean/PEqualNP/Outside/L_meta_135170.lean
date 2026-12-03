import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135170_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [14, 2]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [16, 13]⟩,
    ⟨.and, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_135170_aux

theorem PEqualNP.Outside.L_meta_135170 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14970179338512671402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135170_aux.witness (by decide +kernel)
