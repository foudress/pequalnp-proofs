import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135119_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [16, 8]⟩], 17⟩

end PEqualNP.Outside.L_meta_135119_aux

theorem PEqualNP.Outside.L_meta_135119 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443893409224524559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135119_aux.witness (by decide +kernel)
