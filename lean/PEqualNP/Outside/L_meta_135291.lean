import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135291_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135291_aux

theorem PEqualNP.Outside.L_meta_135291 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974134236035831040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135291_aux.witness (by decide +kernel)
