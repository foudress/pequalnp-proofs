import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135560_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135560_aux

theorem PEqualNP.Outside.L_meta_135560 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17939394593576696627 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135560_aux.witness (by decide +kernel)
