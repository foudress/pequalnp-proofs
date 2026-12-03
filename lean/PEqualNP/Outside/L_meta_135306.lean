import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135306_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135306_aux

theorem PEqualNP.Outside.L_meta_135306 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6190901104158097600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135306_aux.witness (by decide +kernel)
