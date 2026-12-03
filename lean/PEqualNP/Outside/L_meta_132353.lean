import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132353_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [15, 1]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132353_aux

theorem PEqualNP.Outside.L_meta_132353 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3707925329071700216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132353_aux.witness (by decide +kernel)
