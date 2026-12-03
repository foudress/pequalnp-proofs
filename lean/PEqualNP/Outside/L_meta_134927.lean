import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134927_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_134927_aux

theorem PEqualNP.Outside.L_meta_134927 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9263764247925478868 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134927_aux.witness (by decide +kernel)
