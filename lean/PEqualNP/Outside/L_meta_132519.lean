import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132519_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.and, [15, 10]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132519_aux

theorem PEqualNP.Outside.L_meta_132519 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14736002833578996735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132519_aux.witness (by decide +kernel)
