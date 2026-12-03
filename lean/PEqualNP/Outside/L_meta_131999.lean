import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131999_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [8, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131999_aux

theorem PEqualNP.Outside.L_meta_131999 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11562861199786803440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131999_aux.witness (by decide +kernel)
