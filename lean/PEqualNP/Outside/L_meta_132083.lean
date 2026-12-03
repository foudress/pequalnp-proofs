import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132083_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132083_aux

theorem PEqualNP.Outside.L_meta_132083 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9006208227455171242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132083_aux.witness (by decide +kernel)
