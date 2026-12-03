import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132157_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132157_aux

theorem PEqualNP.Outside.L_meta_132157 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14371975616354888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132157_aux.witness (by decide +kernel)
