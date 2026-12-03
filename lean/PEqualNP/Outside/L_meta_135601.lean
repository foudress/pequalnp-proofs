import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135601_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135601_aux

theorem PEqualNP.Outside.L_meta_135601 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446548833089375854 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135601_aux.witness (by decide +kernel)
