import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135274_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135274_aux

theorem PEqualNP.Outside.L_meta_135274 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13802476281113886270 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135274_aux.witness (by decide +kernel)
