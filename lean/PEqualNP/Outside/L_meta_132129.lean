import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132129_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132129_aux

theorem PEqualNP.Outside.L_meta_132129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659337000908781312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132129_aux.witness (by decide +kernel)
