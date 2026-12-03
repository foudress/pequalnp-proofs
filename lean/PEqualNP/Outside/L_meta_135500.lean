import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135500_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135500_aux

theorem PEqualNP.Outside.L_meta_135500 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3744733745165399808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135500_aux.witness (by decide +kernel)
