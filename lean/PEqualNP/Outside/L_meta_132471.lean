import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132471_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [7, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132471_aux

theorem PEqualNP.Outside.L_meta_132471 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8584461371103257772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132471_aux.witness (by decide +kernel)
