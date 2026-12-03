import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132177_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132177_aux

theorem PEqualNP.Outside.L_meta_132177 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445242879559349041 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132177_aux.witness (by decide +kernel)
