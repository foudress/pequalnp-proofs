import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132223_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132223_aux

theorem PEqualNP.Outside.L_meta_132223 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16986182590070328081 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132223_aux.witness (by decide +kernel)
