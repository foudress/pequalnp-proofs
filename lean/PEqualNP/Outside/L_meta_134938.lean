import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134938_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_134938_aux

theorem PEqualNP.Outside.L_meta_134938 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18382514023203667120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134938_aux.witness (by decide +kernel)
