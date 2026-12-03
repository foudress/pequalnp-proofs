import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132013_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.and, [12, 0]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132013_aux

theorem PEqualNP.Outside.L_meta_132013 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15923843151161219594 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132013_aux.witness (by decide +kernel)
