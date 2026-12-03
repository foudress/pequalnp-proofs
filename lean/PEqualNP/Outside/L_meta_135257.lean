import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135257_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_135257_aux

theorem PEqualNP.Outside.L_meta_135257 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17654110720033308458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135257_aux.witness (by decide +kernel)
