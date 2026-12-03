import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135114_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135114_aux

theorem PEqualNP.Outside.L_meta_135114 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7367927379873819370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135114_aux.witness (by decide +kernel)
