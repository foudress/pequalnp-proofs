import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132455_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132455_aux

theorem PEqualNP.Outside.L_meta_132455 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11815193401819112320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132455_aux.witness (by decide +kernel)
