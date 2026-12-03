import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135113_aux

theorem PEqualNP.Outside.L_meta_135113 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17872807924793673757 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135113_aux.witness (by decide +kernel)
