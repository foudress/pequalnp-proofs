import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135289_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_135289_aux

theorem PEqualNP.Outside.L_meta_135289 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578660968922281814 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135289_aux.witness (by decide +kernel)
