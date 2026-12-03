import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135501_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135501_aux

theorem PEqualNP.Outside.L_meta_135501 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12307440372514030343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135501_aux.witness (by decide +kernel)
