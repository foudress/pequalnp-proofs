import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131863_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131863_aux

theorem PEqualNP.Outside.L_meta_131863 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437170617368244400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131863_aux.witness (by decide +kernel)
