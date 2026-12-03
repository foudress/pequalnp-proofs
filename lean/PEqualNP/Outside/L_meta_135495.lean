import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135495_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135495_aux

theorem PEqualNP.Outside.L_meta_135495 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6150472160910573552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135495_aux.witness (by decide +kernel)
