import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132130_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 12]⟩,
    ⟨.and, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_132130_aux

theorem PEqualNP.Outside.L_meta_132130 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4299529169886824448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132130_aux.witness (by decide +kernel)
