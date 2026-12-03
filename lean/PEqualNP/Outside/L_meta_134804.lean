import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134804_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [8, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134804_aux

theorem PEqualNP.Outside.L_meta_134804 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442286791721822816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134804_aux.witness (by decide +kernel)
