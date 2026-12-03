import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134824_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134824_aux

theorem PEqualNP.Outside.L_meta_134824 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445124677512789964 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134824_aux.witness (by decide +kernel)
