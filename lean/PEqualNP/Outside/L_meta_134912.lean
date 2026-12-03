import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134912_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_134912_aux

theorem PEqualNP.Outside.L_meta_134912 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192718869942039552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134912_aux.witness (by decide +kernel)
