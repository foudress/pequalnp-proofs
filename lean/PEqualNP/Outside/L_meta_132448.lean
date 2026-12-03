import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132448_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132448_aux

theorem PEqualNP.Outside.L_meta_132448 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363770792914509277 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132448_aux.witness (by decide +kernel)
