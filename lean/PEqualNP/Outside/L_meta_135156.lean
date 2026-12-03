import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135156_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [9, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135156_aux

theorem PEqualNP.Outside.L_meta_135156 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229718036154742661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135156_aux.witness (by decide +kernel)
