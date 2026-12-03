import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131969_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131969_aux

theorem PEqualNP.Outside.L_meta_131969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148257933470247584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131969_aux.witness (by decide +kernel)
