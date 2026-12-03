import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134913_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134913_aux

theorem PEqualNP.Outside.L_meta_134913 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289003276224565247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134913_aux.witness (by decide +kernel)
