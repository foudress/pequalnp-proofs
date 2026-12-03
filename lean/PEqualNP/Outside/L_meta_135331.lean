import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135331_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135331_aux

theorem PEqualNP.Outside.L_meta_135331 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974468737528072408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135331_aux.witness (by decide +kernel)
