import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132347_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132347_aux

theorem PEqualNP.Outside.L_meta_132347 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17285078156377702657 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132347_aux.witness (by decide +kernel)
