import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131988_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.and, [0, 16]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_131988_aux

theorem PEqualNP.Outside.L_meta_131988 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17050852631005690618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131988_aux.witness (by decide +kernel)
