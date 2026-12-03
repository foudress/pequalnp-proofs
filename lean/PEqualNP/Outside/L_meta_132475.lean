import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132475_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132475_aux

theorem PEqualNP.Outside.L_meta_132475 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838266817403456499 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132475_aux.witness (by decide +kernel)
