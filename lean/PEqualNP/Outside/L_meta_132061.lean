import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132061_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 4]⟩,
    ⟨.and, [15, 0]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132061_aux

theorem PEqualNP.Outside.L_meta_132061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10064136695725362959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132061_aux.witness (by decide +kernel)
