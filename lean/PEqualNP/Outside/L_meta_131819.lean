import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131819_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [16, 14]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131819_aux

theorem PEqualNP.Outside.L_meta_131819 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098701764444356420 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131819_aux.witness (by decide +kernel)
