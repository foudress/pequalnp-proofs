import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135115_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135115_aux

theorem PEqualNP.Outside.L_meta_135115 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12276681052437634899 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135115_aux.witness (by decide +kernel)
