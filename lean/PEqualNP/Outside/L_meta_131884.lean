import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131884_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_131884_aux

theorem PEqualNP.Outside.L_meta_131884 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3372332781736550592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131884_aux.witness (by decide +kernel)
