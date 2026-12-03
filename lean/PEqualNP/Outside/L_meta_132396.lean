import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132396_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [13, 4]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132396_aux

theorem PEqualNP.Outside.L_meta_132396 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5905082448305848320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132396_aux.witness (by decide +kernel)
