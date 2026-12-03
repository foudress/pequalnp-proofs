import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135599_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135599_aux

theorem PEqualNP.Outside.L_meta_135599 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6182318588935538444 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135599_aux.witness (by decide +kernel)
