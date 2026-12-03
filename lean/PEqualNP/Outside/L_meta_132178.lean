import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132178_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132178_aux

theorem PEqualNP.Outside.L_meta_132178 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4539769158639827514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132178_aux.witness (by decide +kernel)
