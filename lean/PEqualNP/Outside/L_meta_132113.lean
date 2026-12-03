import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132113_aux

theorem PEqualNP.Outside.L_meta_132113 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (944917359703821564 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132113_aux.witness (by decide +kernel)
