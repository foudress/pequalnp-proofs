import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135163_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135163_aux

theorem PEqualNP.Outside.L_meta_135163 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17618350576968463735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135163_aux.witness (by decide +kernel)
