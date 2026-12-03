import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134905_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134905_aux

theorem PEqualNP.Outside.L_meta_134905 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16498317479160823903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134905_aux.witness (by decide +kernel)
