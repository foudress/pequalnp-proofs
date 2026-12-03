import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134399_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [14, 1]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134399_aux

theorem PEqualNP.Outside.L_meta_134399 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229705755496279295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134399_aux.witness (by decide +kernel)
