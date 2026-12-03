import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132389_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132389_aux

theorem PEqualNP.Outside.L_meta_132389 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11598428085950808064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132389_aux.witness (by decide +kernel)
