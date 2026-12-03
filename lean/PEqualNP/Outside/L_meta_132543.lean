import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132543_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [15, 7]⟩], 16⟩

end PEqualNP.Outside.L_meta_132543_aux

theorem PEqualNP.Outside.L_meta_132543 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18207191964152799392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132543_aux.witness (by decide +kernel)
