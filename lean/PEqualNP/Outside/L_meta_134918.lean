import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134918_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134918_aux

theorem PEqualNP.Outside.L_meta_134918 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6157546729479211562 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134918_aux.witness (by decide +kernel)
