import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131997_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 0]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.and, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131997_aux

theorem PEqualNP.Outside.L_meta_131997 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1013010776231702506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131997_aux.witness (by decide +kernel)
