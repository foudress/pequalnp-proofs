import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135565_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135565_aux

theorem PEqualNP.Outside.L_meta_135565 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432294880102687621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135565_aux.witness (by decide +kernel)
