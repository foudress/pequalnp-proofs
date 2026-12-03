import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135511_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135511_aux

theorem PEqualNP.Outside.L_meta_135511 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987461877519769519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135511_aux.witness (by decide +kernel)
