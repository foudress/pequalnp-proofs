import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135555_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [15, 7]⟩], 16⟩

end PEqualNP.Outside.L_meta_135555_aux

theorem PEqualNP.Outside.L_meta_135555 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17717255418807386094 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135555_aux.witness (by decide +kernel)
