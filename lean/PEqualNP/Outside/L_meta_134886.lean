import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134886_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134886_aux

theorem PEqualNP.Outside.L_meta_134886 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15638073875553530879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134886_aux.witness (by decide +kernel)
