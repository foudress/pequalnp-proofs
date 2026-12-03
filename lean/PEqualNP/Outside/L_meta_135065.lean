import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135065_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [12, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135065_aux

theorem PEqualNP.Outside.L_meta_135065 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12924485752399372368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135065_aux.witness (by decide +kernel)
