import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132193_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132193_aux

theorem PEqualNP.Outside.L_meta_132193 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15986896717943148823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132193_aux.witness (by decide +kernel)
