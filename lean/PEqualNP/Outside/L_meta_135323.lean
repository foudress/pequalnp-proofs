import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135323_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135323_aux

theorem PEqualNP.Outside.L_meta_135323 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940276255592786483 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135323_aux.witness (by decide +kernel)
