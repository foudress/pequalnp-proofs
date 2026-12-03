import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132440_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132440_aux

theorem PEqualNP.Outside.L_meta_132440 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (379428543572278508 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132440_aux.witness (by decide +kernel)
