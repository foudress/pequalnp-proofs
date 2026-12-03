import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131982_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_131982_aux

theorem PEqualNP.Outside.L_meta_131982 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8895606534038356736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131982_aux.witness (by decide +kernel)
