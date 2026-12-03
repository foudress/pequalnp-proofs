import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135277_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135277_aux

theorem PEqualNP.Outside.L_meta_135277 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302871929511484684 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135277_aux.witness (by decide +kernel)
