import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132345_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [16, 2]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132345_aux

theorem PEqualNP.Outside.L_meta_132345 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302666415073665778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132345_aux.witness (by decide +kernel)
