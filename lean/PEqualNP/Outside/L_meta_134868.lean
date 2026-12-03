import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134868_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [13, 4]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [15, 10]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134868_aux

theorem PEqualNP.Outside.L_meta_134868 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226080950480076014 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134868_aux.witness (by decide +kernel)
