import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132397_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [15, 1]⟩,
    ⟨.or, [16, 13]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132397_aux

theorem PEqualNP.Outside.L_meta_132397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909821375970738227 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132397_aux.witness (by decide +kernel)
