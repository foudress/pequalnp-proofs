import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132414_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132414_aux

theorem PEqualNP.Outside.L_meta_132414 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17605947827464105710 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132414_aux.witness (by decide +kernel)
