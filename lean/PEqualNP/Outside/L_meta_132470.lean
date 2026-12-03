import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132470_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132470_aux

theorem PEqualNP.Outside.L_meta_132470 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9839764704422365327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132470_aux.witness (by decide +kernel)
