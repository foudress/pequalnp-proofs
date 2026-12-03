import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132020_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 6]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_132020_aux

theorem PEqualNP.Outside.L_meta_132020 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230040056700141548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132020_aux.witness (by decide +kernel)
