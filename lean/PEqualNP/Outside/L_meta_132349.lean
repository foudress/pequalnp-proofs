import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132349_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [14, 6]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132349_aux

theorem PEqualNP.Outside.L_meta_132349 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974344582899193343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132349_aux.witness (by decide +kernel)
