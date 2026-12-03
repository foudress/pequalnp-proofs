import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135165_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135165_aux

theorem PEqualNP.Outside.L_meta_135165 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5769668282733883392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135165_aux.witness (by decide +kernel)
