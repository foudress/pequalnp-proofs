import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132444_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.and, [15, 5]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132444_aux

theorem PEqualNP.Outside.L_meta_132444 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229722470045210106 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132444_aux.witness (by decide +kernel)
