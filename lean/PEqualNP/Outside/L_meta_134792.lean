import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134792_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_134792_aux

theorem PEqualNP.Outside.L_meta_134792 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17782171543443736270 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134792_aux.witness (by decide +kernel)
