import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131504_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [15, 12]⟩], 16⟩

end PEqualNP.Outside.L_meta_131504_aux

theorem PEqualNP.Outside.L_meta_131504 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2147161269324021504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131504_aux.witness (by decide +kernel)
