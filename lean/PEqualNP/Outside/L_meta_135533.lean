import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135533_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135533_aux

theorem PEqualNP.Outside.L_meta_135533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14983044363418302327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135533_aux.witness (by decide +kernel)
