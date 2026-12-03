import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132241_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132241_aux

theorem PEqualNP.Outside.L_meta_132241 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4480419402607328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132241_aux.witness (by decide +kernel)
