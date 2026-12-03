import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134830_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134830_aux

theorem PEqualNP.Outside.L_meta_134830 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18382297418547333144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134830_aux.witness (by decide +kernel)
