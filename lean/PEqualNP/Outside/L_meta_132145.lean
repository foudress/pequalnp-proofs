import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132145_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 10]⟩], 16⟩

end PEqualNP.Outside.L_meta_132145_aux

theorem PEqualNP.Outside.L_meta_132145 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14626225918335172821 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132145_aux.witness (by decide +kernel)
