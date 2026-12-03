import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134926_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134926_aux

theorem PEqualNP.Outside.L_meta_134926 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363048803392794109 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134926_aux.witness (by decide +kernel)
