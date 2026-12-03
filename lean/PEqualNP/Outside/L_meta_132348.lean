import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132348_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.or, [14, 3]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132348_aux

theorem PEqualNP.Outside.L_meta_132348 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12259642578276743024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132348_aux.witness (by decide +kernel)
