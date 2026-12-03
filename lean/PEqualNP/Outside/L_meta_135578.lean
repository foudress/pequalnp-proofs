import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135578_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_135578_aux

theorem PEqualNP.Outside.L_meta_135578 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207380904809374991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135578_aux.witness (by decide +kernel)
