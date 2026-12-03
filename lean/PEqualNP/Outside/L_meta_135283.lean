import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135283_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135283_aux

theorem PEqualNP.Outside.L_meta_135283 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14901472769764993536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135283_aux.witness (by decide +kernel)
