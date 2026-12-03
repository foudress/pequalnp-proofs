import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131867_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_131867_aux

theorem PEqualNP.Outside.L_meta_131867 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15591445394873106634 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131867_aux.witness (by decide +kernel)
