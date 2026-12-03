import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132398_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [16, 9]⟩], 17⟩

end PEqualNP.Outside.L_meta_132398_aux

theorem PEqualNP.Outside.L_meta_132398 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13811005691533426828 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132398_aux.witness (by decide +kernel)
