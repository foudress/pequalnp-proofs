import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134893_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_134893_aux

theorem PEqualNP.Outside.L_meta_134893 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974429023150791539 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134893_aux.witness (by decide +kernel)
