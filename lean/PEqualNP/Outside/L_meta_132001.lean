import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132001_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132001_aux

theorem PEqualNP.Outside.L_meta_132001 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11579212801711931289 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132001_aux.witness (by decide +kernel)
