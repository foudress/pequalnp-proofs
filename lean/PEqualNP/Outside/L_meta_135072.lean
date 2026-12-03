import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135072_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135072_aux

theorem PEqualNP.Outside.L_meta_135072 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57597782133612704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135072_aux.witness (by decide +kernel)
