import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132574_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132574_aux

theorem PEqualNP.Outside.L_meta_132574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249862320201617391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132574_aux.witness (by decide +kernel)
