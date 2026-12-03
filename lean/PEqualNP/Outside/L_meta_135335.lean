import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135335_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135335_aux

theorem PEqualNP.Outside.L_meta_135335 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829767442183875077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135335_aux.witness (by decide +kernel)
