import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134939_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_134939_aux

theorem PEqualNP.Outside.L_meta_134939 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423055661911889795 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134939_aux.witness (by decide +kernel)
