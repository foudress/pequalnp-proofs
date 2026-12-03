import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131837_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_131837_aux

theorem PEqualNP.Outside.L_meta_131837 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17173858152489222192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131837_aux.witness (by decide +kernel)
