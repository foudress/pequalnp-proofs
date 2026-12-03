import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132428_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132428_aux

theorem PEqualNP.Outside.L_meta_132428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18407599557081294663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132428_aux.witness (by decide +kernel)
