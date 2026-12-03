import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134858_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_134858_aux

theorem PEqualNP.Outside.L_meta_134858 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13546580697326559071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134858_aux.witness (by decide +kernel)
