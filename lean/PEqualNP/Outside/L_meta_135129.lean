import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135129_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_135129_aux

theorem PEqualNP.Outside.L_meta_135129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766740258259207943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135129_aux.witness (by decide +kernel)
