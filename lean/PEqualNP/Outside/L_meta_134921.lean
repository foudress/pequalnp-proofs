import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134921_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [15, 8]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134921_aux

theorem PEqualNP.Outside.L_meta_134921 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (230528006194073032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134921_aux.witness (by decide +kernel)
