import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132045_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [15, 10]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132045_aux

theorem PEqualNP.Outside.L_meta_132045 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16145947941516978715 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132045_aux.witness (by decide +kernel)
