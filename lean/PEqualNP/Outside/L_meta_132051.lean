import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132051_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132051_aux

theorem PEqualNP.Outside.L_meta_132051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192543991393705008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132051_aux.witness (by decide +kernel)
