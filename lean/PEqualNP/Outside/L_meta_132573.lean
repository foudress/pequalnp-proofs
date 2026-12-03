import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132573_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132573_aux

theorem PEqualNP.Outside.L_meta_132573 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16280796266310468095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132573_aux.witness (by decide +kernel)
