import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132094_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132094_aux

theorem PEqualNP.Outside.L_meta_132094 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12948468104055160814 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132094_aux.witness (by decide +kernel)
