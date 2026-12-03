import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132238_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132238_aux

theorem PEqualNP.Outside.L_meta_132238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (922244688678254760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132238_aux.witness (by decide +kernel)
