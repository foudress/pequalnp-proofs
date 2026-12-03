import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135070_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 11]⟩,
    ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_135070_aux

theorem PEqualNP.Outside.L_meta_135070 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14939509036366154820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135070_aux.witness (by decide +kernel)
