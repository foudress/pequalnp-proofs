import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132048_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132048_aux

theorem PEqualNP.Outside.L_meta_132048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249940595963629343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132048_aux.witness (by decide +kernel)
