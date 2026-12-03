import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134875_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_134875_aux

theorem PEqualNP.Outside.L_meta_134875 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14709825863858499503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134875_aux.witness (by decide +kernel)
