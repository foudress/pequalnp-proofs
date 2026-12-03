import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132408_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [14, 1]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132408_aux

theorem PEqualNP.Outside.L_meta_132408 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13975093031975616512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132408_aux.witness (by decide +kernel)
