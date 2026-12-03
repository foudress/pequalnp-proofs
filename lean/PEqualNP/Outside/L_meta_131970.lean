import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131970_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_131970_aux

theorem PEqualNP.Outside.L_meta_131970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1322572816459663496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131970_aux.witness (by decide +kernel)
