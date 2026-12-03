import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132409_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132409_aux

theorem PEqualNP.Outside.L_meta_132409 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17325348280964022271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132409_aux.witness (by decide +kernel)
