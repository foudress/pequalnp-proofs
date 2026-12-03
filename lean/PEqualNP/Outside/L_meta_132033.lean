import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132033_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [13, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.and, [16, 12]⟩,
    ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132033_aux

theorem PEqualNP.Outside.L_meta_132033 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9857527190085693632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132033_aux.witness (by decide +kernel)
