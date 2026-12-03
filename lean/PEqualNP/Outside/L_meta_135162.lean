import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_135162_aux

theorem PEqualNP.Outside.L_meta_135162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432294953234967179 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135162_aux.witness (by decide +kernel)
