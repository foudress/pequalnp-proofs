import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132429_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132429_aux

theorem PEqualNP.Outside.L_meta_132429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9198721709308905480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132429_aux.witness (by decide +kernel)
