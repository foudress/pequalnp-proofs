import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132162_aux

theorem PEqualNP.Outside.L_meta_132162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738254681172082831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132162_aux.witness (by decide +kernel)
