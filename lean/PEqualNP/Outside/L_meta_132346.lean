import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132346_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 13]⟩,
    ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132346_aux

theorem PEqualNP.Outside.L_meta_132346 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838300524418673203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132346_aux.witness (by decide +kernel)
