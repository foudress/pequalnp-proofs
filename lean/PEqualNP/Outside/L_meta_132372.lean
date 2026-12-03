import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132372_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.or, [13, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [16, 10]⟩,
    ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132372_aux

theorem PEqualNP.Outside.L_meta_132372 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086315984238444551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132372_aux.witness (by decide +kernel)
