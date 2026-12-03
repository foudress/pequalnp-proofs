import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132126_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [16, 14]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132126_aux

theorem PEqualNP.Outside.L_meta_132126 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16916270084123568131 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132126_aux.witness (by decide +kernel)
