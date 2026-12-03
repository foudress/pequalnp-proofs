import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135292_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135292_aux

theorem PEqualNP.Outside.L_meta_135292 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17712082314793649413 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135292_aux.witness (by decide +kernel)
