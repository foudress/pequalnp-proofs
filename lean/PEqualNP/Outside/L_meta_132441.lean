import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132441_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [14, 4]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132441_aux

theorem PEqualNP.Outside.L_meta_132441 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (26824012413734928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132441_aux.witness (by decide +kernel)
