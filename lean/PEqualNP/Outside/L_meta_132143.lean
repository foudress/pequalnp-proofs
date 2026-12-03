import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132143_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132143_aux

theorem PEqualNP.Outside.L_meta_132143 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216453522717211376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132143_aux.witness (by decide +kernel)
