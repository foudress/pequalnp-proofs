import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135074_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135074_aux

theorem PEqualNP.Outside.L_meta_135074 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149707385273408797 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135074_aux.witness (by decide +kernel)
