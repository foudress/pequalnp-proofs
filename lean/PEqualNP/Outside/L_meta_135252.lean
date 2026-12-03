import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135252_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.or, [13, 3]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135252_aux

theorem PEqualNP.Outside.L_meta_135252 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084954904976166657 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135252_aux.witness (by decide +kernel)
