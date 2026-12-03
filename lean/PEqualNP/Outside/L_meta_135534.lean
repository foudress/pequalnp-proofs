import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135534_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135534_aux

theorem PEqualNP.Outside.L_meta_135534 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18377765480724873301 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135534_aux.witness (by decide +kernel)
