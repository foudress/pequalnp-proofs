import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132521_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132521_aux

theorem PEqualNP.Outside.L_meta_132521 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229622083898048767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132521_aux.witness (by decide +kernel)
