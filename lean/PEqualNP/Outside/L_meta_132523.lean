import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132523_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132523_aux

theorem PEqualNP.Outside.L_meta_132523 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17822986007525977668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132523_aux.witness (by decide +kernel)
