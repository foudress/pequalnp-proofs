import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133033_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133033_aux

theorem PEqualNP.Outside.L_meta_133033 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4027048070368784576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133033_aux.witness (by decide +kernel)
