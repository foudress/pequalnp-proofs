import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135118_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135118_aux

theorem PEqualNP.Outside.L_meta_135118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6347925160438856908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135118_aux.witness (by decide +kernel)
