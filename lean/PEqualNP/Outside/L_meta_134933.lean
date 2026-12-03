import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134933_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.or, [14, 9]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134933_aux

theorem PEqualNP.Outside.L_meta_134933 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14901266282447096832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134933_aux.witness (by decide +kernel)
