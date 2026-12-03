import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132449_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132449_aux

theorem PEqualNP.Outside.L_meta_132449 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (215890200511901936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132449_aux.witness (by decide +kernel)
