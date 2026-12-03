import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135281_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135281_aux

theorem PEqualNP.Outside.L_meta_135281 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432283518508769299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135281_aux.witness (by decide +kernel)
