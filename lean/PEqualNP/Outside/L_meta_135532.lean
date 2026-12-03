import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135532_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [15, 12]⟩], 16⟩

end PEqualNP.Outside.L_meta_135532_aux

theorem PEqualNP.Outside.L_meta_135532 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288106770513993735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135532_aux.witness (by decide +kernel)
