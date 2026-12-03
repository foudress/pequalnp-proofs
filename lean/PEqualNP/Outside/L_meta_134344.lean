import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134344_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134344_aux

theorem PEqualNP.Outside.L_meta_134344 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13905662094947822250 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134344_aux.witness (by decide +kernel)
