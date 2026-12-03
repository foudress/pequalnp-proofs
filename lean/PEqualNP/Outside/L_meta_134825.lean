import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134825_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134825_aux

theorem PEqualNP.Outside.L_meta_134825 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362995602722717713 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134825_aux.witness (by decide +kernel)
