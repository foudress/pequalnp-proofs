import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132434_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132434_aux

theorem PEqualNP.Outside.L_meta_132434 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444766017948068008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132434_aux.witness (by decide +kernel)
