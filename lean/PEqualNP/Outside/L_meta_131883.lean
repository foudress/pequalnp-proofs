import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131883_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [14, 7]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131883_aux

theorem PEqualNP.Outside.L_meta_131883 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12442509721428827153 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131883_aux.witness (by decide +kernel)
