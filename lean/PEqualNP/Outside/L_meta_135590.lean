import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135590_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135590_aux

theorem PEqualNP.Outside.L_meta_135590 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422724876262410847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135590_aux.witness (by decide +kernel)
