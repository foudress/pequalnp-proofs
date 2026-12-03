import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132350_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [8, 16]⟩,
    ⟨.and, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_132350_aux

theorem PEqualNP.Outside.L_meta_132350 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14747129340227245056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132350_aux.witness (by decide +kernel)
