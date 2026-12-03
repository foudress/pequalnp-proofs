import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135527_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [13, 1]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.or, [15, 12]⟩], 16⟩

end PEqualNP.Outside.L_meta_135527_aux

theorem PEqualNP.Outside.L_meta_135527 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17651004376074696446 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135527_aux.witness (by decide +kernel)
