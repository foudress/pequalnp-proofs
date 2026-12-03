import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132035_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 12]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132035_aux

theorem PEqualNP.Outside.L_meta_132035 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70425898733172730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132035_aux.witness (by decide +kernel)
