import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132002_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 13]⟩], 16⟩

end PEqualNP.Outside.L_meta_132002_aux

theorem PEqualNP.Outside.L_meta_132002 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152657613440965852 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132002_aux.witness (by decide +kernel)
