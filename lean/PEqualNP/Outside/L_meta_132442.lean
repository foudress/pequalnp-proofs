import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132442_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 7]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132442_aux

theorem PEqualNP.Outside.L_meta_132442 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3529757776860160746 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132442_aux.witness (by decide +kernel)
