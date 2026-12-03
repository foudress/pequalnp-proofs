import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131805_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [13, 6]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131805_aux

theorem PEqualNP.Outside.L_meta_131805 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4336045190704835072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131805_aux.witness (by decide +kernel)
