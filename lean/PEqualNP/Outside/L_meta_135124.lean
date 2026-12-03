import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135124_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135124_aux

theorem PEqualNP.Outside.L_meta_135124 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216791810562521800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135124_aux.witness (by decide +kernel)
