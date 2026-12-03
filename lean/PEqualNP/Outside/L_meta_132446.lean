import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132446_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 0]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132446_aux

theorem PEqualNP.Outside.L_meta_132446 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3672809123307061248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132446_aux.witness (by decide +kernel)
