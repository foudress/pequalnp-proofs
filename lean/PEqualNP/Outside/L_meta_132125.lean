import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132125_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_132125_aux

theorem PEqualNP.Outside.L_meta_132125 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16141148231575732462 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132125_aux.witness (by decide +kernel)
