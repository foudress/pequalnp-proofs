import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135494_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135494_aux

theorem PEqualNP.Outside.L_meta_135494 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086362237262299393 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135494_aux.witness (by decide +kernel)
