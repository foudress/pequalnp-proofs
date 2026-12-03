import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132016_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132016_aux

theorem PEqualNP.Outside.L_meta_132016 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5066270308847037088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132016_aux.witness (by decide +kernel)
