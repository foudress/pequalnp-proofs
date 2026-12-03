import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135160_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135160_aux

theorem PEqualNP.Outside.L_meta_135160 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398423823313075452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135160_aux.witness (by decide +kernel)
