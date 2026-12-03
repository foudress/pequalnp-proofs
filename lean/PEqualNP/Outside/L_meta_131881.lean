import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131881_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131881_aux

theorem PEqualNP.Outside.L_meta_131881 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23928976503223138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131881_aux.witness (by decide +kernel)
