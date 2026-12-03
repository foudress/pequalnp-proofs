import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135062_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135062_aux

theorem PEqualNP.Outside.L_meta_135062 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10150269504478572772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135062_aux.witness (by decide +kernel)
