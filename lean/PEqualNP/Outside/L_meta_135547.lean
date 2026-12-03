import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135547_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135547_aux

theorem PEqualNP.Outside.L_meta_135547 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6728058969305832944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135547_aux.witness (by decide +kernel)
