import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132377_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132377_aux

theorem PEqualNP.Outside.L_meta_132377 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699992544352373506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132377_aux.witness (by decide +kernel)
