import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132511_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132511_aux

theorem PEqualNP.Outside.L_meta_132511 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16206485395123837337 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132511_aux.witness (by decide +kernel)
