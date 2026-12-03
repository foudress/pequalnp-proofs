import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134880_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134880_aux

theorem PEqualNP.Outside.L_meta_134880 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15343218574108808396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134880_aux.witness (by decide +kernel)
