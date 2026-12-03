import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132132_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132132_aux

theorem PEqualNP.Outside.L_meta_132132 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771999557399094033 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132132_aux.witness (by decide +kernel)
