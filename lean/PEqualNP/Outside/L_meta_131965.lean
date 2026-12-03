import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131965_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [13, 2]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_131965_aux

theorem PEqualNP.Outside.L_meta_131965 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250066946397629128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131965_aux.witness (by decide +kernel)
