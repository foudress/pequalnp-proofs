import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132438_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [7, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132438_aux

theorem PEqualNP.Outside.L_meta_132438 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14846959131152080213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132438_aux.witness (by decide +kernel)
