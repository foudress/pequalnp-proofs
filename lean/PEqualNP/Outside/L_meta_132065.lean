import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132065_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.and, [0, 16]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132065_aux

theorem PEqualNP.Outside.L_meta_132065 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229573463268029562 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132065_aux.witness (by decide +kernel)
