import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132461_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.or, [15, 7]⟩,
    ⟨.and, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_132461_aux

theorem PEqualNP.Outside.L_meta_132461 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557414417347915844 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132461_aux.witness (by decide +kernel)
