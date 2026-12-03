import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135295_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135295_aux

theorem PEqualNP.Outside.L_meta_135295 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17212098866233059513 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135295_aux.witness (by decide +kernel)
