import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132413_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132413_aux

theorem PEqualNP.Outside.L_meta_132413 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13839492385644408558 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132413_aux.witness (by decide +kernel)
