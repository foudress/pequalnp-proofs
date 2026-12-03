import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132371_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132371_aux

theorem PEqualNP.Outside.L_meta_132371 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (409546778420716192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132371_aux.witness (by decide +kernel)
