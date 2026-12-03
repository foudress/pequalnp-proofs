import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134915_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_134915_aux

theorem PEqualNP.Outside.L_meta_134915 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723426012140675308 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134915_aux.witness (by decide +kernel)
