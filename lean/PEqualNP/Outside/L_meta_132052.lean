import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132052_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [14, 3]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132052_aux

theorem PEqualNP.Outside.L_meta_132052 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11651094887766547729 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132052_aux.witness (by decide +kernel)
