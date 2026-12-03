import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132283_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132283_aux

theorem PEqualNP.Outside.L_meta_132283 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9765905672234858240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132283_aux.witness (by decide +kernel)
