import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135535_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.and, [15, 13]⟩], 16⟩

end PEqualNP.Outside.L_meta_135535_aux

theorem PEqualNP.Outside.L_meta_135535 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3092348940548964352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135535_aux.witness (by decide +kernel)
