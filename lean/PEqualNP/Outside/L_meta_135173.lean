import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135173_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135173_aux

theorem PEqualNP.Outside.L_meta_135173 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14760829618946248543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135173_aux.witness (by decide +kernel)
