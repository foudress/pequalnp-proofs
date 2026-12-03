import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132095_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132095_aux

theorem PEqualNP.Outside.L_meta_132095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12306273761212499200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132095_aux.witness (by decide +kernel)
