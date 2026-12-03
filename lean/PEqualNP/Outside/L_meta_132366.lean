import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132366_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.and, [9, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132366_aux

theorem PEqualNP.Outside.L_meta_132366 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6908469946733330560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132366_aux.witness (by decide +kernel)
