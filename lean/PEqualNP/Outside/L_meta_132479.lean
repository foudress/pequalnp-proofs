import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132479_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132479_aux

theorem PEqualNP.Outside.L_meta_132479 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (713037579454592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132479_aux.witness (by decide +kernel)
