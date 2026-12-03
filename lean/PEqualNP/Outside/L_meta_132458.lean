import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132458_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132458_aux

theorem PEqualNP.Outside.L_meta_132458 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432758693810032730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132458_aux.witness (by decide +kernel)
