import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132388_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132388_aux

theorem PEqualNP.Outside.L_meta_132388 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16557313645960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132388_aux.witness (by decide +kernel)
