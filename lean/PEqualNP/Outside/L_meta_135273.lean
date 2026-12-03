import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135273_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135273_aux

theorem PEqualNP.Outside.L_meta_135273 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4587757248036011240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135273_aux.witness (by decide +kernel)
