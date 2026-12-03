import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135168_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135168_aux

theorem PEqualNP.Outside.L_meta_135168 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8357081088899678208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135168_aux.witness (by decide +kernel)
