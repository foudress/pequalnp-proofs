import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135325_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135325_aux

theorem PEqualNP.Outside.L_meta_135325 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339967577303540967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135325_aux.witness (by decide +kernel)
