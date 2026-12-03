import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135117_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135117_aux

theorem PEqualNP.Outside.L_meta_135117 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617298735953869448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135117_aux.witness (by decide +kernel)
