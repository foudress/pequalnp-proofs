import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132365_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132365_aux

theorem PEqualNP.Outside.L_meta_132365 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872317016482994112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132365_aux.witness (by decide +kernel)
