import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132192_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132192_aux

theorem PEqualNP.Outside.L_meta_132192 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216079164215328773 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132192_aux.witness (by decide +kernel)
