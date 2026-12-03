import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135496_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 10]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135496_aux

theorem PEqualNP.Outside.L_meta_135496 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6485282420701548270 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135496_aux.witness (by decide +kernel)
