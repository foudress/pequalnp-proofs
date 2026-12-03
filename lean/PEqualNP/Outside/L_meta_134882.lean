import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134882_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [6, 16]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_134882_aux

theorem PEqualNP.Outside.L_meta_134882 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11592441732077213013 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134882_aux.witness (by decide +kernel)
