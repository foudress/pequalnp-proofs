import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134859_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134859_aux

theorem PEqualNP.Outside.L_meta_134859 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428767612441666447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134859_aux.witness (by decide +kernel)
