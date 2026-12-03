import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134923_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134923_aux

theorem PEqualNP.Outside.L_meta_134923 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829514670473150462 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134923_aux.witness (by decide +kernel)
