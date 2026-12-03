import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134857_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_134857_aux

theorem PEqualNP.Outside.L_meta_134857 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152705704118253704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134857_aux.witness (by decide +kernel)
