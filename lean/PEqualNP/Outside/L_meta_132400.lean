import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132400_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [16, 9]⟩], 17⟩

end PEqualNP.Outside.L_meta_132400_aux

theorem PEqualNP.Outside.L_meta_132400 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223569070631985247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132400_aux.witness (by decide +kernel)
