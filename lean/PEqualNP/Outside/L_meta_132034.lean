import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132034_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [12, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132034_aux

theorem PEqualNP.Outside.L_meta_132034 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294091952672964615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132034_aux.witness (by decide +kernel)
