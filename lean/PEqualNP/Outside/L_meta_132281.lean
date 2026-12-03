import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132281_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [14, 4]⟩,
    ⟨.and, [15, 7]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132281_aux

theorem PEqualNP.Outside.L_meta_132281 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259495391869556160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132281_aux.witness (by decide +kernel)
