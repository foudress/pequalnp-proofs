import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132462_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132462_aux

theorem PEqualNP.Outside.L_meta_132462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14423340939281891391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132462_aux.witness (by decide +kernel)
