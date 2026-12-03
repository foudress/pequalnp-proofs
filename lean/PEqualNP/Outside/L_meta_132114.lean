import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132114_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132114_aux

theorem PEqualNP.Outside.L_meta_132114 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14614175292450209672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132114_aux.witness (by decide +kernel)
