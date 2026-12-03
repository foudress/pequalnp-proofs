import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132390_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132390_aux

theorem PEqualNP.Outside.L_meta_132390 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17903963733260443680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132390_aux.witness (by decide +kernel)
