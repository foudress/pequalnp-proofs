import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134850_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134850_aux

theorem PEqualNP.Outside.L_meta_134850 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217261379211440947 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134850_aux.witness (by decide +kernel)
