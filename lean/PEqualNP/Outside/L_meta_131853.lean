import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131853_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131853_aux

theorem PEqualNP.Outside.L_meta_131853 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22694798867865804 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131853_aux.witness (by decide +kernel)
