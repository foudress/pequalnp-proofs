import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132127_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132127_aux

theorem PEqualNP.Outside.L_meta_132127 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3318285277468879584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132127_aux.witness (by decide +kernel)
