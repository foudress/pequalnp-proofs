import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132405_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132405_aux

theorem PEqualNP.Outside.L_meta_132405 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12460524401540728695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132405_aux.witness (by decide +kernel)
