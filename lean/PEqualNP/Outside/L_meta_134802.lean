import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134802_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [4, 16]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_134802_aux

theorem PEqualNP.Outside.L_meta_134802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (580331327587156036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134802_aux.witness (by decide +kernel)
