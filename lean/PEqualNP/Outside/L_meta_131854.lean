import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131854_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.or, [14, 7]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131854_aux

theorem PEqualNP.Outside.L_meta_131854 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204201052176704259 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131854_aux.witness (by decide +kernel)
