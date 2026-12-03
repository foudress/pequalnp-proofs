import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135632_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [13, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135632_aux

theorem PEqualNP.Outside.L_meta_135632 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3963228137490887418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135632_aux.witness (by decide +kernel)
