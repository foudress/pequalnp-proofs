import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135563_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135563_aux

theorem PEqualNP.Outside.L_meta_135563 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1296757339419840270 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135563_aux.witness (by decide +kernel)
