import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135125_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [16, 11]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135125_aux

theorem PEqualNP.Outside.L_meta_135125 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12326277411913977053 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135125_aux.witness (by decide +kernel)
