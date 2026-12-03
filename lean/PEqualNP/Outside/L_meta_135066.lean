import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135066_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135066_aux

theorem PEqualNP.Outside.L_meta_135066 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (614768321942322380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135066_aux.witness (by decide +kernel)
