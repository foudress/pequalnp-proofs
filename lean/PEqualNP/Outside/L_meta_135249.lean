import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135249_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135249_aux

theorem PEqualNP.Outside.L_meta_135249 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4555240902040252528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135249_aux.witness (by decide +kernel)
