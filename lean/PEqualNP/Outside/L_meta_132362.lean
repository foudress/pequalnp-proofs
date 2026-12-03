import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132362_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132362_aux

theorem PEqualNP.Outside.L_meta_132362 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424215076170880479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132362_aux.witness (by decide +kernel)
