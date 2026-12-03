import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132433_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.or, [14, 7]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132433_aux

theorem PEqualNP.Outside.L_meta_132433 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17194931118384676799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132433_aux.witness (by decide +kernel)
