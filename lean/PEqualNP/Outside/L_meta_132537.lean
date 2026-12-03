import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132537_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 0]⟩,
    ⟨.and, [15, 13]⟩], 16⟩

end PEqualNP.Outside.L_meta_132537_aux

theorem PEqualNP.Outside.L_meta_132537 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9847830524443973119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132537_aux.witness (by decide +kernel)
