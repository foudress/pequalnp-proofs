import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132447_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [14, 5]⟩,
    ⟨.and, [16, 11]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132447_aux

theorem PEqualNP.Outside.L_meta_132447 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216831841485254656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132447_aux.witness (by decide +kernel)
