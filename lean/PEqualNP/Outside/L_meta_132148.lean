import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132148_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [15, 11]⟩], 16⟩

end PEqualNP.Outside.L_meta_132148_aux

theorem PEqualNP.Outside.L_meta_132148 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70639158754329792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132148_aux.witness (by decide +kernel)
