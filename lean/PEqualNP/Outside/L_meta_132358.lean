import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132358_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [13, 5]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132358_aux

theorem PEqualNP.Outside.L_meta_132358 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16933534598556730306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132358_aux.witness (by decide +kernel)
