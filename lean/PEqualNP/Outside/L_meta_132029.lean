import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132029_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132029_aux

theorem PEqualNP.Outside.L_meta_132029 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438580933268393352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132029_aux.witness (by decide +kernel)
