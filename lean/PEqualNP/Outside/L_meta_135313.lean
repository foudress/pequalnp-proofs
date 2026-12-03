import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135313_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135313_aux

theorem PEqualNP.Outside.L_meta_135313 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655115780491642325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135313_aux.witness (by decide +kernel)
