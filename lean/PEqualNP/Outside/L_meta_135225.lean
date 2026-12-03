import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135225_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [9, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [14, 5]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135225_aux

theorem PEqualNP.Outside.L_meta_135225 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13850680066800331298 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135225_aux.witness (by decide +kernel)
