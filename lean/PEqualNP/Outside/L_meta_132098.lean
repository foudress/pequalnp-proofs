import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132098_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132098_aux

theorem PEqualNP.Outside.L_meta_132098 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770588157257950115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132098_aux.witness (by decide +kernel)
