import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132084_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132084_aux

theorem PEqualNP.Outside.L_meta_132084 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987941995098395840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132084_aux.witness (by decide +kernel)
