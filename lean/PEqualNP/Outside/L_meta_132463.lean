import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132463_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 9]⟩], 17⟩

end PEqualNP.Outside.L_meta_132463_aux

theorem PEqualNP.Outside.L_meta_132463 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6339946395579450248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132463_aux.witness (by decide +kernel)
