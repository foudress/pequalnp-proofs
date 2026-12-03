import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135503_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [14, 5]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135503_aux

theorem PEqualNP.Outside.L_meta_135503 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229529281806467080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135503_aux.witness (by decide +kernel)
