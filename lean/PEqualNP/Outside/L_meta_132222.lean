import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132222_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132222_aux

theorem PEqualNP.Outside.L_meta_132222 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17154192288101765393 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132222_aux.witness (by decide +kernel)
