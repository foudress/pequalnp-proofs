import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134346_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134346_aux

theorem PEqualNP.Outside.L_meta_134346 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2699345022970800810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134346_aux.witness (by decide +kernel)
