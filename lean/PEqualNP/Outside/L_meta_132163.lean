import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132163_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132163_aux

theorem PEqualNP.Outside.L_meta_132163 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9274037201966639786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132163_aux.witness (by decide +kernel)
