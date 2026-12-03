import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132081_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132081_aux

theorem PEqualNP.Outside.L_meta_132081 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17653236207982878754 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132081_aux.witness (by decide +kernel)
