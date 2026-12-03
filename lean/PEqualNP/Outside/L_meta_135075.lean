import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135075_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135075_aux

theorem PEqualNP.Outside.L_meta_135075 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6289276670684229824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135075_aux.witness (by decide +kernel)
