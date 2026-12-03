import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135635_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [14, 9]⟩,
    ⟨.or, [15, 8]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_135635_aux

theorem PEqualNP.Outside.L_meta_135635 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216775508493530591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135635_aux.witness (by decide +kernel)
