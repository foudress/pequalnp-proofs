import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132351_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.or, [16, 13]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132351_aux

theorem PEqualNP.Outside.L_meta_132351 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4677691897260161584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132351_aux.witness (by decide +kernel)
