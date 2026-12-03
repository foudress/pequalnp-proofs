import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132068_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [16, 11]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132068_aux

theorem PEqualNP.Outside.L_meta_132068 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16339274074763038719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132068_aux.witness (by decide +kernel)
