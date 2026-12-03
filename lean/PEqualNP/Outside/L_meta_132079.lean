import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132079_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132079_aux

theorem PEqualNP.Outside.L_meta_132079 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (62954226168340608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132079_aux.witness (by decide +kernel)
