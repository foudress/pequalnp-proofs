import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132080_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132080_aux

theorem PEqualNP.Outside.L_meta_132080 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9800097724217016533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132080_aux.witness (by decide +kernel)
