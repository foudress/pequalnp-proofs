import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135261_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135261_aux

theorem PEqualNP.Outside.L_meta_135261 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758290249407789658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135261_aux.witness (by decide +kernel)
