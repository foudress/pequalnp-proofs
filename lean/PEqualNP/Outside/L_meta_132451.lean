import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132451_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132451_aux

theorem PEqualNP.Outside.L_meta_132451 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339034491040281395 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132451_aux.witness (by decide +kernel)
