import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132062_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 9]⟩], 17⟩

end PEqualNP.Outside.L_meta_132062_aux

theorem PEqualNP.Outside.L_meta_132062 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5677063067368749568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132062_aux.witness (by decide +kernel)
