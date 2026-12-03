import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131885_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_131885_aux

theorem PEqualNP.Outside.L_meta_131885 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15602960310233788416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131885_aux.witness (by decide +kernel)
