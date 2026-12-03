import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132379_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132379_aux

theorem PEqualNP.Outside.L_meta_132379 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14704195668890591402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132379_aux.witness (by decide +kernel)
