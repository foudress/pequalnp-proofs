import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132097_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_132097_aux

theorem PEqualNP.Outside.L_meta_132097 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582041219943126100 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132097_aux.witness (by decide +kernel)
