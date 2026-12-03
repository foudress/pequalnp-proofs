import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132526_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132526_aux

theorem PEqualNP.Outside.L_meta_132526 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18325422109541531733 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132526_aux.witness (by decide +kernel)
