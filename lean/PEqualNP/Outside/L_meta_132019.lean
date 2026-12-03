import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132019_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [14, 5]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132019_aux

theorem PEqualNP.Outside.L_meta_132019 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9172987793625362560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132019_aux.witness (by decide +kernel)
