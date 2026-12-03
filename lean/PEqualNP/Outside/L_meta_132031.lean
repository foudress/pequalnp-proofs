import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132031_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [13, 0]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132031_aux

theorem PEqualNP.Outside.L_meta_132031 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12388747050914480385 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132031_aux.witness (by decide +kernel)
