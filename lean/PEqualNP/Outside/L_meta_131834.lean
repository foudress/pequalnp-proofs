import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131834_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131834_aux

theorem PEqualNP.Outside.L_meta_131834 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14603726341296675603 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131834_aux.witness (by decide +kernel)
