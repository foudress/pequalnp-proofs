import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132099_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132099_aux

theorem PEqualNP.Outside.L_meta_132099 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3028803208337127544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132099_aux.witness (by decide +kernel)
