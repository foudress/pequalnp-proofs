import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134888_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134888_aux

theorem PEqualNP.Outside.L_meta_134888 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15602960164372673331 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134888_aux.witness (by decide +kernel)
