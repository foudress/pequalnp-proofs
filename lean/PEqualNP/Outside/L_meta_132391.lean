import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132391_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.and, [14, 5]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132391_aux

theorem PEqualNP.Outside.L_meta_132391 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12313109537514062595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132391_aux.witness (by decide +kernel)
