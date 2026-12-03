import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135634_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [10, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_135634_aux

theorem PEqualNP.Outside.L_meta_135634 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746719149628850176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135634_aux.witness (by decide +kernel)
