import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131983_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [14, 6]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_131983_aux

theorem PEqualNP.Outside.L_meta_131983 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17203834418322505584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131983_aux.witness (by decide +kernel)
