import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132049_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.and, [12, 0]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132049_aux

theorem PEqualNP.Outside.L_meta_132049 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408463108306608288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132049_aux.witness (by decide +kernel)
