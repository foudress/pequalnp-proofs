import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131985_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131985_aux

theorem PEqualNP.Outside.L_meta_131985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17360515424010960892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131985_aux.witness (by decide +kernel)
