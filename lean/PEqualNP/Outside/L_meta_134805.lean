import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134805_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134805_aux

theorem PEqualNP.Outside.L_meta_134805 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4965832298206342656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134805_aux.witness (by decide +kernel)
