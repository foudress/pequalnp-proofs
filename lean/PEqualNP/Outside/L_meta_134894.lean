import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134894_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134894_aux

theorem PEqualNP.Outside.L_meta_134894 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373785760520457471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134894_aux.witness (by decide +kernel)
