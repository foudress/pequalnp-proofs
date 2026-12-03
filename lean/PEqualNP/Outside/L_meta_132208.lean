import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132208_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132208_aux

theorem PEqualNP.Outside.L_meta_132208 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870547206748049681 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132208_aux.witness (by decide +kernel)
