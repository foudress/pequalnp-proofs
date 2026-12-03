import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132466_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132466_aux

theorem PEqualNP.Outside.L_meta_132466 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700743158569535626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132466_aux.witness (by decide +kernel)
