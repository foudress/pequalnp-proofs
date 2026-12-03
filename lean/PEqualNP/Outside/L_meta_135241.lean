import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135241_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [15, 10]⟩,
    ⟨.or, [14, 7]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135241_aux

theorem PEqualNP.Outside.L_meta_135241 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16520506358320333570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135241_aux.witness (by decide +kernel)
