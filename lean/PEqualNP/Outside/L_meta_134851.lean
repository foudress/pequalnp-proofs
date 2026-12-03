import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134851_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [16, 10]⟩], 17⟩

end PEqualNP.Outside.L_meta_134851_aux

theorem PEqualNP.Outside.L_meta_134851 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1128729607653689480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134851_aux.witness (by decide +kernel)
