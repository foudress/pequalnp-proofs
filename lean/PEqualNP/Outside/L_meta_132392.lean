import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132392_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132392_aux

theorem PEqualNP.Outside.L_meta_132392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12320910632592085008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132392_aux.witness (by decide +kernel)
