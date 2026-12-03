import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132077_aux

theorem PEqualNP.Outside.L_meta_132077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8568941377933606600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132077_aux.witness (by decide +kernel)
