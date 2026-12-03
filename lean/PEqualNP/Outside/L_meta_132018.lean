import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132018_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132018_aux

theorem PEqualNP.Outside.L_meta_132018 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374957470616319606 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132018_aux.witness (by decide +kernel)
