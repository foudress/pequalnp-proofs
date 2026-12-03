import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132443_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132443_aux

theorem PEqualNP.Outside.L_meta_132443 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302644342617018384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132443_aux.witness (by decide +kernel)
