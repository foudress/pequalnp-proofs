import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135127_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135127_aux

theorem PEqualNP.Outside.L_meta_135127 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17208149197733202063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135127_aux.witness (by decide +kernel)
