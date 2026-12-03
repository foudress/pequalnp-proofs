import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132211_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [15, 10]⟩,
    ⟨.or, [16, 7]⟩], 17⟩

end PEqualNP.Outside.L_meta_132211_aux

theorem PEqualNP.Outside.L_meta_132211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11579880213865037040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132211_aux.witness (by decide +kernel)
