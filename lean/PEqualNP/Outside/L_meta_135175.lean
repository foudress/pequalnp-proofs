import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135175_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135175_aux

theorem PEqualNP.Outside.L_meta_135175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229498682043048096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135175_aux.witness (by decide +kernel)
