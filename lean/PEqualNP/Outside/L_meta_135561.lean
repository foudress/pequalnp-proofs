import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135561_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135561_aux

theorem PEqualNP.Outside.L_meta_135561 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422799716675807999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135561_aux.witness (by decide +kernel)
