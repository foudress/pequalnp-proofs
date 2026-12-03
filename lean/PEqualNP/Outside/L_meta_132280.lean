import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132280_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132280_aux

theorem PEqualNP.Outside.L_meta_132280 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1095500553777248994 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132280_aux.witness (by decide +kernel)
