import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135254_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [0, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135254_aux

theorem PEqualNP.Outside.L_meta_135254 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (359730495157370618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135254_aux.witness (by decide +kernel)
