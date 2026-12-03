import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132256_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132256_aux

theorem PEqualNP.Outside.L_meta_132256 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16335588289572348149 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132256_aux.witness (by decide +kernel)
