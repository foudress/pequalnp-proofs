import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132430_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132430_aux

theorem PEqualNP.Outside.L_meta_132430 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (130903452090896076 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132430_aux.witness (by decide +kernel)
