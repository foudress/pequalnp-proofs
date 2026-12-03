import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132180_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132180_aux

theorem PEqualNP.Outside.L_meta_132180 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3381676586148962464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132180_aux.witness (by decide +kernel)
