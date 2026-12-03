import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134828_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134828_aux

theorem PEqualNP.Outside.L_meta_134828 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289360705601492258 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134828_aux.witness (by decide +kernel)
