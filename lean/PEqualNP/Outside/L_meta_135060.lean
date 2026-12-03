import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135060_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_135060_aux

theorem PEqualNP.Outside.L_meta_135060 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16493570297973440524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135060_aux.witness (by decide +kernel)
