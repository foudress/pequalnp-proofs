import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135223_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135223_aux

theorem PEqualNP.Outside.L_meta_135223 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15983799681163526143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135223_aux.witness (by decide +kernel)
