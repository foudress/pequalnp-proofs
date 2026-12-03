import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135324_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135324_aux

theorem PEqualNP.Outside.L_meta_135324 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1238505345369811456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135324_aux.witness (by decide +kernel)
