import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135592_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135592_aux

theorem PEqualNP.Outside.L_meta_135592 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17267345925377954065 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135592_aux.witness (by decide +kernel)
