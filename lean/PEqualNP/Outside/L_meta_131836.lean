import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131836_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 1]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131836_aux

theorem PEqualNP.Outside.L_meta_131836 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223385357899074589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131836_aux.witness (by decide +kernel)
