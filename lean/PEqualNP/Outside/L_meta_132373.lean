import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132373_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 10]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132373_aux

theorem PEqualNP.Outside.L_meta_132373 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6003952860525032384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132373_aux.witness (by decide +kernel)
