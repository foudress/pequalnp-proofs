import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132431_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [13, 4]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [16, 14]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132431_aux

theorem PEqualNP.Outside.L_meta_132431 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17212100270798908428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132431_aux.witness (by decide +kernel)
