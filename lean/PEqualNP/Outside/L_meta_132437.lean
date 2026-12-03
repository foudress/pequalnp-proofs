import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132437_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [14, 6]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132437_aux

theorem PEqualNP.Outside.L_meta_132437 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15693060911188866042 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132437_aux.witness (by decide +kernel)
