import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131972_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [13, 0]⟩,
    ⟨.and, [16, 7]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_131972_aux

theorem PEqualNP.Outside.L_meta_131972 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2569360248513495176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131972_aux.witness (by decide +kernel)
