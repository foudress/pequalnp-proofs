import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132361_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132361_aux

theorem PEqualNP.Outside.L_meta_132361 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365599780517279350 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132361_aux.witness (by decide +kernel)
