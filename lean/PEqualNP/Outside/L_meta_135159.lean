import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135159_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135159_aux

theorem PEqualNP.Outside.L_meta_135159 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7128847244201083008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135159_aux.witness (by decide +kernel)
