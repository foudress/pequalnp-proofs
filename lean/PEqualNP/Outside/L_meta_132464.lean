import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132464_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132464_aux

theorem PEqualNP.Outside.L_meta_132464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3084117798659094664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132464_aux.witness (by decide +kernel)
