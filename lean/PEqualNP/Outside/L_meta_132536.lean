import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132536_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132536_aux

theorem PEqualNP.Outside.L_meta_132536 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149409936902401 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132536_aux.witness (by decide +kernel)
