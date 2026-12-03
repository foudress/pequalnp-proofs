import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135566_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_135566_aux

theorem PEqualNP.Outside.L_meta_135566 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1412741121734389904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135566_aux.witness (by decide +kernel)
