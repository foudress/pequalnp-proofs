import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134829_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.and, [13, 3]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_134829_aux

theorem PEqualNP.Outside.L_meta_134829 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756325661786898181 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134829_aux.witness (by decide +kernel)
