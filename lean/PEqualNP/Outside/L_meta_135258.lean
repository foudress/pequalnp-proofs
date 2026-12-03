import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135258_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135258_aux

theorem PEqualNP.Outside.L_meta_135258 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249895440591388467 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135258_aux.witness (by decide +kernel)
