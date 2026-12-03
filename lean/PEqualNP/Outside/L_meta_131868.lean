import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131868_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131868_aux

theorem PEqualNP.Outside.L_meta_131868 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12393906173367152913 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131868_aux.witness (by decide +kernel)
