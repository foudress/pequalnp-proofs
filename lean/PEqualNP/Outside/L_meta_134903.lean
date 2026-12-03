import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134903_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134903_aux

theorem PEqualNP.Outside.L_meta_134903 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6004392189847724032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134903_aux.witness (by decide +kernel)
