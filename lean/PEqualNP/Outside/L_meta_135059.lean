import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135059_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135059_aux

theorem PEqualNP.Outside.L_meta_135059 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1513444224822596992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135059_aux.witness (by decide +kernel)
