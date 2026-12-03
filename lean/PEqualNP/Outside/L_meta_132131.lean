import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132131_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132131_aux

theorem PEqualNP.Outside.L_meta_132131 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411742072888164621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132131_aux.witness (by decide +kernel)
