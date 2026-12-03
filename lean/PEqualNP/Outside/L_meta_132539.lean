import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132539_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132539_aux

theorem PEqualNP.Outside.L_meta_132539 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2859547719912861568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132539_aux.witness (by decide +kernel)
