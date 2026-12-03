import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135504_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_135504_aux

theorem PEqualNP.Outside.L_meta_135504 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441149900275115236 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135504_aux.witness (by decide +kernel)
