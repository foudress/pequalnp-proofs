import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132015_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132015_aux

theorem PEqualNP.Outside.L_meta_132015 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8391460048551575296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132015_aux.witness (by decide +kernel)
