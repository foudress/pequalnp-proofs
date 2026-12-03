import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131886_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_131886_aux

theorem PEqualNP.Outside.L_meta_131886 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659528045049093439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131886_aux.witness (by decide +kernel)
