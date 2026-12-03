import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132047_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132047_aux

theorem PEqualNP.Outside.L_meta_132047 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2233255523063488512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132047_aux.witness (by decide +kernel)
