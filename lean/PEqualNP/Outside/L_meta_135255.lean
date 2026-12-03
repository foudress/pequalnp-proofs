import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135255_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [14, 4]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_135255_aux

theorem PEqualNP.Outside.L_meta_135255 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12294826986445165841 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135255_aux.witness (by decide +kernel)
