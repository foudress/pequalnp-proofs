import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132395_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 0]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132395_aux

theorem PEqualNP.Outside.L_meta_132395 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12749709604003263487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132395_aux.witness (by decide +kernel)
