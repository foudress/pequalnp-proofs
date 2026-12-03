import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132575_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132575_aux

theorem PEqualNP.Outside.L_meta_132575 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339070221370982493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132575_aux.witness (by decide +kernel)
