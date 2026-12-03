import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132467_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132467_aux

theorem PEqualNP.Outside.L_meta_132467 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6845557530556236366 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132467_aux.witness (by decide +kernel)
