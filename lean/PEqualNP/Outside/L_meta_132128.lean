import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132128_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.or, [15, 6]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132128_aux

theorem PEqualNP.Outside.L_meta_132128 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226143634707731729 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132128_aux.witness (by decide +kernel)
