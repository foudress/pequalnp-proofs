import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132164_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [16, 10]⟩], 17⟩

end PEqualNP.Outside.L_meta_132164_aux

theorem PEqualNP.Outside.L_meta_132164 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18143312973086182661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132164_aux.witness (by decide +kernel)
